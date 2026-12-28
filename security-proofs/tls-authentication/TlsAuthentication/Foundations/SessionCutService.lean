module

public import TlsAuthentication.Foundations.SessionCutFlight
public import TlsAuthentication.Foundations.SessionBridgePacket
import all TlsAuthentication.Foundations.OriginsWire
import all TlsAuthentication.Foundations.OriginsEmit
import all TlsAuthentication.Foundations.Channel
import all TlsAuthentication.Witness.ClientRecords
import all TlsAuthentication.Targets.Game
import all tls.Messages.Session
import all tls.Records.Output
import all tls.Wire

/-!
# Recovering the bounded actual sender

An arbitrary history can contain many sends and client calls. Follow the
specific finish entry back to the transition that sealed its fragments.
Relating the service's internal flight to the issued wire uses the exact
hello and CertificateVerify transcripts, with no hash inversion.
-/
namespace TlsAuthentication.Foundations.Origins.SessionCut
open Targets Composition Experiment Spec.TlsConn Spec.TlsClient Spec.Tlsext Service

variable {Ω S A : Type} {g : Game Ω S A} {plan : ServicePlan S} {srv : Server S}
  {s : S} {h : History} {id : Nat} {peer : ServerSend} {b : Wire}

private def Sealed (peer : ServerSend) (reply : Bytes) : Prop :=
  ∃ (clear raw : Bytes) (parts : List Bytes),
    reply = clear ++ raw ∧ parts.length ≤ Channel.maxSeals ∧
    sealRecords peer.beforeFinished.serverHandshakeSecret 0 parts = some raw ∧
    peer.beforeFinished.helloTranscript ++ parts.flatten =
      peer.beforeFinished.transcript ++ Wire.bytes peer.finished

private theorem frames (wire : Wire) (suite : Spec.Tls13.Suite) :
    wire.helloBytes suite ++ wire.encryptedFlight =
      (wire.helloBytes suite ++ (messages wire).dropLast.flatten) ++
        Wire.bytes wire.finished.toHandshake := by
  rw [Origins.transcript]
  simp only [Wire.encryptedFlight,Wire.throughSignature,Wire.throughCertificate,
    Wire.beforeCertificate,List.append_assoc]

private theorem seal_step {i : Nat} {packet reply : Bytes} {next : S}
    (step : plan.Step srv s i packet next reply h) (member : Entry.finish id peer ∈ h) :
    id = i ∧ Sealed peer reply := by
  unfold ServicePlan.Step at step
  split at step
  · obtain ⟨_,_,_,_,_,action⟩ := step
    split at action
    · rw [action.2.1] at member; contradiction
    · rw [action.2.1] at member; contradiction
    · rw [action.2.2.1] at member; contradiction
    obtain ⟨_,_,_,_,_,_,exchange⟩ := action
    split at exchange
    · rw [exchange.2] at member; contradiction
    rename_i share shared ex
    split at exchange
    · rw [exchange.2] at member; contradiction
    obtain ⟨_,_,signed⟩ := exchange
    dsimp only at signed
    split at signed
    · rw [signed.2] at member; contradiction
    obtain ⟨_,_,_,ct,_,_,_,_,_,_,_,_,_,_,_,limit,sealedOk,output,log⟩ := signed
    rw [log] at member
    simp at member
    obtain ⟨rfl,rfl⟩ := member
    refine ⟨rfl,_,ct,_,output,limit,sealedOk,?_⟩
    rw [Witness.Site.Direct.messages_join]
    exact frames _ _
  · rw [step.2.2] at member; contradiction

private theorem seal_script (honest : HonestServer g plan) (program : Script) (s : S)
    (log : List (Call × Result))
    (member : Entry.finish id peer ∈ history g.server program s log) :
    ∃ reply, Entry.output id reply ∈ history g.server program s log ∧ Sealed peer reply := by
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
      · rename_i same running
        obtain ⟨out,yes,proof⟩ := ih r s tail (by simpa using member)
        exact ⟨out, by rw [history,ite_eq_right same,ite_eq_right running]; exact List.mem_cons_of_mem _ yes, proof⟩
  | corrupt key next ih =>
    rw [history] at member
    obtain ⟨out,yes,proof⟩ := ih ((g.server.credential s key).getD []) s log (by simpa using member)
    exact ⟨out,by rw [history]; exact List.mem_cons_of_mem _ yes,proof⟩
  | server i packet next ih =>
    obtain ⟨s',reply,entries,received⟩ :
        ∃ s' reply entries, g.server.receive s i packet = (s',reply,entries) :=
      ⟨_,_,_,rfl⟩
    rw [history,received] at member ⊢
    simp only [List.mem_append,List.mem_singleton,reduceCtorEq,false_or,or_false] at member
    have step := honest.transition _ _ _ _ _ _ received
    rcases member with here | later
    · obtain ⟨rfl,proof⟩ := seal_step step here
      exact ⟨reply,by simp,proof⟩
    · obtain ⟨out,yes,proof⟩ := ih reply s' log later
      exact ⟨out,by simp [yes],proof⟩

/-- The bound comes from the service transition that emitted this reply,
rather than from an assumed maximum on incoming or outgoing BIO writes. -/
public theorem issued_seals (honest : HonestServer g plan) (a : A) (ω : Ω) (v : Observation)
    (issued : Issued (g.log a ω v) id peer b) :
    ∃ (clear raw : Bytes) (parts : List Bytes),
      Entry.output id (clear ++ raw) ∈ g.log a ω v ∧ parts.length ≤ Channel.maxSeals ∧
      sealRecords peer.beforeFinished.serverHandshakeSecret 0 parts = some raw ∧
      parts.flatten = b.encryptedFlight := by
  obtain ⟨_,mem,clear,raw,parts,rfl,limit,sealedOk,eq⟩ :=
    seal_script honest (g.script a ω) (g.initial ω) v.log (finish_mem issued)
  refine ⟨clear,raw,parts,mem,limit,sealedOk,?_⟩
  rw [issued.2.2.2.1,issued.2.2.2.2.1,issued.2.2.1,
    ← Origins.transcript,← frames] at eq
  exact List.append_cancel_left eq

end TlsAuthentication.Foundations.Origins.SessionCut
