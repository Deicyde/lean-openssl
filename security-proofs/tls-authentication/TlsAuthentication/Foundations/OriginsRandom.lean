module

public import TlsAuthentication.Foundations.OriginsSigning
import all TlsAuthentication.Foundations.OriginsWire
import all tls.Messages.Session
import all tls.Messages.HelloChecks
import all tls.KeySchedule
import all tls.Wire

/-!
# Uniqueness of server sessions from the public ServerHello random

A prior signature names a slot. Any other match for the same wire would
have the same server random in a different slot. This argument applies to
both direct and retry handshakes and needs no assumptions about client success.
-/

namespace TlsAuthentication.Foundations.Origins
open Targets Experiment Spec.TlsConn Spec.TlsClient Spec.Tlsext Service

variable {Ω S A : Type} {g : Game Ω S A} {plan : ServicePlan S} {srv : Server S}
  {s : S} {h : History} {id : Nat} {peer : ServerSend} {b : Wire}

private theorem suffix_eq {α : Type} {xs ys a b : List α}
    (same : xs ++ a = ys ++ b) (width : xs.length = ys.length) : a = b := by
  have tail := congrArg (List.drop xs.length) same
  rw [List.drop_left,width,List.drop_left] at tail
  exact tail

private theorem last_hello {x y : Wire} {suite : Spec.Tls13.Suite}
    (vx : x.Valid) (vy : y.Valid) (eq : x.helloBytes suite = y.helloBytes suite) :
    Wire.bytes x.serverHello.toHandshake = Wire.bytes y.serverHello.toHandshake := by
  cases hx : x.retry with
  | none =>
    cases hy : y.retry with
    | none =>
      simp only [Wire.helloBytes,hx,hy] at eq
      exact (split_message eq).2
    | some r => exact (distinct _ vx hx hy eq).elim
  | some r =>
    cases hy : y.retry with
    | none => exact (distinct _ vy hy hx eq.symm).elim
    | some s =>
      simp only [Wire.helloBytes,hx,hy,List.append_assoc] at eq
      have same := suffix_eq eq (by simp [Wire.frame,Spec.Tls13.transcriptHash])
      exact (split_message (split_message same).2).2

/-- The Finished corresponds to a real offer and a parsed ServerHello whose
random is taken from the slot tape before any adaptive network interaction. -/
private def Sent (srv : Server S) (plan : ServicePlan S) (s : S)
    (id : Nat) (peer : ServerSend) : Prop :=
  id < plan.slots ∧ Names peer.beforeFinished.offer peer.name ∧
    ∃ wire : Wire, wire.Valid ∧
      peer.beforeFinished.helloTranscript = wire.helloBytes peer.beforeFinished.suite ∧
      ∃ hello, serverHelloOf (Wire.bytes wire.serverHello.toHandshake) = some hello ∧
        hello.random.toList = (srv.ephemeral s id).take 32

private theorem sent_step {i : Nat} {packet reply : Bytes} {next : S}
    (step : plan.Step srv s i packet next reply h) (member : Entry.finish id peer ∈ h) :
    Sent srv plan s id peer := by
  unfold ServicePlan.Step at step
  split at step
  · rename_i active
    obtain ⟨_,_,_,_,_,action⟩ := step
    split at action
    · rw [action.2.1] at member; contradiction
    · rw [action.2.1] at member; contradiction
    · rw [action.2.2.1] at member; contradiction
    obtain ⟨_,_,_,_,_,selected,exchange⟩ := action
    split at exchange
    · rw [exchange.2] at member; contradiction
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
    obtain ⟨_,_,sh,_,read,_,_,random,_⟩ := negotiated
    exact ⟨active.1,selected.2.2.2.1,_,valid,rfl,sh,read,random⟩
  · rw [step.2.2] at member; contradiction

private theorem sent_script (honest : HonestServer g plan) (program : Script) (s : S)
    (log : List (Call × Result))
    (member : Entry.finish id peer ∈ history g.server program s log) :
    Sent g.server plan s id peer := by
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
    · exact sent_step step here
    · have sent := ih reply s' log later
      have keep := (honest.serverLocal.2 _ _ _ _ _ _ received).2.1
      unfold Sent at sent
      rw [keep] at sent
      exact sent

/-- A concrete session identifier is bounded. Both the parsed service name
and ServerHello are about the actual session in the log. -/
public theorem issued_random (honest : HonestServer g plan) (a : A) (ω : Ω) (v : Observation)
    (issued : Issued (g.log a ω v) id peer b) :
    id < plan.slots ∧ Names peer.beforeFinished.offer peer.name ∧
      ∃ hello, serverHelloOf (Wire.bytes b.serverHello.toHandshake) = some hello ∧
        hello.random.toList = (g.server.ephemeral (g.initial ω) id).take 32 := by
  obtain ⟨lt,names,wire,valid,eq,hello,read,random⟩ :=
    sent_script honest (g.script a ω) (g.initial ω) v.log (finish_mem issued)
  have same := last_hello issued.1 valid (issued.2.2.2.1.symm.trans eq)
  exact ⟨lt,names,hello,by rw [same]; exact read,random⟩

@[expose] public def RepeatedRandom (srv : Server S) (plan : ServicePlan S) (s : S) : Prop :=
  ∃ i, i < plan.slots ∧ ∃ j, j < plan.slots ∧ i ≠ j ∧
    (srv.ephemeral s i).take 32 = (srv.ephemeral s j).take 32

public theorem single_slot (one : plan.slots ≤ 1) : ¬ RepeatedRandom srv plan s := by
  rintro ⟨i,hi,j,hj,ne,_⟩
  omega

/-- A matching server is automatically unique unless two distinct session
slots have equal 32-byte public randoms. -/
public theorem unique_of_match (honest : HonestServer g plan) (a : A) (ω : Ω)
    (v : Observation) {last : State} {w : Flight}
    (matched : Matches (g.publicInput ω) (g.log a ω v) last w b id)
    (fresh : ¬ RepeatedRandom g.server plan (g.initial ω)) :
    UniquePeer (g.publicInput ω) (g.log a ω v) last w b := by
  refine ⟨id,matched,?_⟩
  intro j other
  obtain ⟨_,iSent,_⟩ := matched
  obtain ⟨_,jSent,_⟩ := other
  obtain ⟨iBound,_,iHello,iRead,iRandom⟩ := issued_random honest a ω v iSent
  obtain ⟨jBound,_,jHello,jRead,jRandom⟩ := issued_random honest a ω v jSent
  have eq := Option.some.inj (jRead.symm.trans iRead)
  subst jHello
  exact Classical.byContradiction fun ne =>
    fresh ⟨j,jBound,id,iBound,ne,jRandom.symm.trans iRandom⟩

end TlsAuthentication.Foundations.Origins
