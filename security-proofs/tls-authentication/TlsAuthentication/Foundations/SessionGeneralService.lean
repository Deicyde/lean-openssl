module

public import TlsAuthentication.Foundations.SessionGeneralSplit
import all TlsAuthentication.Foundations.OriginsRandom
import all TlsAuthentication.Foundations.OriginsWire
import all tls.Messages.HelloChecks
import all tls.Config
import all tls.Messages.Session
import all tls.KeySchedule
import all tls.Wire
import all tls.Wire.Presentation

/-!
# Recovering the effective client offer and selected suite of a logged service

Only the final offer matters here, so the synthetic retry digest need
never be inverted. The result uses service transitions on the original
adaptive script, including arbitrary server queries and disclosures.
-/

namespace TlsAuthentication.Foundations.Origins
open Targets Experiment Spec.TlsConn Spec.TlsClient Spec.Tlsext Service Spec.Tlsext.Presentation

variable {Ω S A : Type} {g : Game Ω S A} {plan : ServicePlan S} {srv : Server S}
  {s : S} {h : History} {id : Nat} {peer : ServerSend} {b c : Wire}

@[expose] public def lastOffer (b : Wire) : Handshake :=
  (b.retry.map Prod.snd).getD b.clientHello

public theorem CommonMessages.last (same : CommonMessages b c) : lastOffer b = lastOffer c := by
  have retry := same.retry
  cases hb : b.retry <;> cases hc : c.retry <;> simp only [hb,hc,Option.map_some,
    Option.map_none,Option.some.injEq,Prod.mk.injEq] at retry
  · simpa only [lastOffer,hb,hc,Option.map_none,Option.getD_none] using same.first
  · contradiction
  · contradiction
  · simpa only [lastOffer,hb,hc,Option.map_some,Option.getD_some] using retry.2

private theorem same_effective {x y : Wire} {suite : Spec.Tls13.Suite}
    (vx : x.Valid) (vy : y.Valid) (eq : x.helloBytes suite = y.helloBytes suite) :
    lastOffer x = lastOffer y := by
  cases hx : x.retry with
  | none =>
    cases hy : y.retry with
    | none =>
      simp only [Wire.helloBytes,hx,hy] at eq
      simp only [lastOffer,hx,hy,Option.map_none,Option.getD_none]
      exact (split_message eq).1
    | some r => exact (distinct _ vx hx hy eq).elim
  | some r =>
    cases hy : y.retry with
    | none => exact (distinct _ vy hy hx eq.symm).elim
    | some z =>
      simp only [Wire.helloBytes,hx,hy,List.append_assoc] at eq
      have same := suffix_eq eq (by simp [Wire.frame,Spec.Tls13.transcriptHash])
      simp only [lastOffer,hx,hy,Option.map_some,Option.getD_some]
      exact (split_message (split_message same).2).1

private theorem flight_offer {slot : Slot} {d : Draft} {hello signature finished : Incoming}
    {offer : ClientHello} {client : KeyShareEntry}
    (selected : Selected slot d offer client) :
    clientHelloMessage (Wire.bytes (lastOffer (flight slot d hello signature finished))) =
      some offer := by
  cases hr : slot.retry <;> simp only [lastOffer,flight,hr,Option.map_some,Option.map_none,
    Option.getD_some,Option.getD_none] <;> exact selected.2.1

/-- The negotiated server key share and its actual input, traced back
to the immutable random tape of this server slot. -/
@[expose] public def ServerSelection (tape : Bytes) (peer : ServerSend) (sh : ServerHello) : Prop :=
  tape.length = 96 ∧ ∃ entry client : KeyShareEntry,
    serverShare sh = some entry ∧ entry.group ∈ supportedGroups ∧
    (offeredShares peer.beforeFinished.offer).find? (fun k => k.group == entry.group) = some client ∧
    Channel.serverExchange entry.group client.key_exchange.items
      ((tape.drop 32).take (Channel.serverWidth entry.group)) =
        some (entry.key_exchange.items,peer.beforeFinished.sharedSecret)

private def ServiceCut (tape : Bytes) (peer : ServerSend) : Prop :=
  ∃ wire : Wire, wire.Valid ∧
    peer.beforeFinished.helloTranscript = wire.helloBytes peer.beforeFinished.suite ∧
    clientHelloMessage (Wire.bytes (lastOffer wire)) = some peer.beforeFinished.offer ∧
    ∃ sh : ServerHello, wire.serverHello.body.items = Codec.encode sh ∧
      Spec.Tls13.cipherSuiteOf? sh.cipher_suite = some peer.beforeFinished.suite ∧
      ServerSelection tape peer sh

private theorem negotiation_step {i : Nat} {packet reply : Bytes} {next : S}
    (step : plan.Step srv s i packet next reply h) (member : Entry.finish id peer ∈ h) :
    ServiceCut (srv.ephemeral s id) peer := by
  unfold ServicePlan.Step at step
  split at step
  · obtain ⟨_,_,_,_,_,action⟩ := step
    split at action
    · rw [action.2.1] at member; contradiction
    · rw [action.2.1] at member; contradiction
    · rw [action.2.2.1] at member; contradiction
    obtain ⟨_,length,_,_,client,selected,exchange⟩ := action
    split at exchange
    · rw [exchange.2] at member; contradiction
    rename_i share shared ex
    split at exchange
    · rw [exchange.2] at member; contradiction
    obtain ⟨_,negotiated,signed⟩ := exchange
    dsimp only at signed
    split at signed
    · rw [signed.2] at member; contradiction
    obtain ⟨_,_,_,_,valid,_,_,_,_,_,_,_,_,_,_,_,_,_,log⟩ := signed
    rw [log] at member
    simp at member
    obtain ⟨rfl,rfl⟩ := member
    obtain ⟨_,_,sh,entry,_,enc,_,_,_,_,sshare,group,bytes,suite,_⟩ := negotiated
    refine ⟨_,valid,rfl,flight_offer selected,sh,enc.symm,suite,
      length,entry,client,sshare,?_,?_,?_⟩
    · rw [group]; exact selected.2.2.2.2.1
    · rw [group]; exact selected.2.2.2.2.2.2.1
    · rw [group,bytes]; exact ex
  · rw [step.2.2] at member; contradiction

private theorem negotiation_script (honest : HonestServer g plan) (program : Script) (s : S)
    (log : List (Call × Result))
    (member : Entry.finish id peer ∈ history g.server program s log) :
    ServiceCut (g.server.ephemeral s id) peer := by
  induction program generalizing s log with
  | stop => rw [history] at member; contradiction
  | client cmd next ih =>
    cases log with
    | nil => rw [history] at member; contradiction
    | cons pair tail =>
      obtain ⟨call,r⟩ := pair
      rw [history] at member
      split at member
      · contradiction
      split at member
      · simp at member
      · exact ih r s tail (by simpa using member)
  | corrupt key next ih =>
    rw [history] at member
    exact ih ((g.server.credential s key).getD []) s log (by simpa using member)
  | server i packet next ih =>
    obtain ⟨s',reply,entries,received⟩ :
        ∃ s' reply entries, g.server.receive s i packet = (s',reply,entries) :=
      ⟨_,_,_,rfl⟩
    rw [history,received] at member
    simp only [List.mem_append,List.mem_singleton,reduceCtorEq,false_or,or_false] at member
    have step := honest.transition _ _ _ _ _ _ received
    rcases member with here | later
    · exact negotiation_step step here
    · have keep := (honest.serverLocal.2 _ _ _ _ _ _ received).2.1
      rw [← keep]
      exact ih reply s' log later

public theorem issued_selection (honest : HonestServer g plan) (a : A)
    (ω : Ω) (v : Observation) (issued : Issued (g.log a ω v) id peer b) :
    clientHelloMessage (Wire.bytes (lastOffer b)) = some peer.beforeFinished.offer ∧
    ∃ sh : ServerHello, b.serverHello.body.items = Codec.encode sh ∧
      Spec.Tls13.cipherSuiteOf? sh.cipher_suite = some peer.beforeFinished.suite ∧
      ServerSelection (g.server.ephemeral (g.initial ω) id) peer sh := by
  obtain ⟨wire,valid,eq,offer,sh,enc,suite,selected⟩ :=
    negotiation_script honest (g.script a ω) (g.initial ω) v.log (finish_mem issued)
  have same := issued.2.2.2.1.symm.trans eq
  rw [same_effective issued.1 valid same]
  have hello := last_hello issued.1 valid same
  have recover := (split_message (x := []) (y := []) (by rw [hello] :
    Wire.bytes b.serverHello.toHandshake ++ [] = Wire.bytes wire.serverHello.toHandshake ++ [])).1
  have bodies := congrArg (fun m : Handshake => m.body.items) recover
  exact ⟨offer,sh,bodies.trans enc,suite,selected⟩

public theorem issued_offer_suite (honest : HonestServer g plan) (a : A)
    (ω : Ω) (v : Observation) (issued : Issued (g.log a ω v) id peer b) :
    clientHelloMessage (Wire.bytes (lastOffer b)) = some peer.beforeFinished.offer ∧
    ∃ sh : ServerHello, b.serverHello.body.items = Codec.encode sh ∧
      Spec.Tls13.cipherSuiteOf? sh.cipher_suite = some peer.beforeFinished.suite := by
  obtain ⟨offer,sh,enc,suite,_⟩ := issued_selection honest a ω v issued
  exact ⟨offer,sh,enc,suite⟩

end TlsAuthentication.Foundations.Origins
