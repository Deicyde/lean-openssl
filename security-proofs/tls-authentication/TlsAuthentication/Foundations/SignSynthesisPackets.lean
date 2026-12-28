module

public import TlsAuthentication.Foundations.CompiledPolicy
import all TlsAuthentication.Foundations.Service
import all TlsAuthentication.Foundations.SignGeneralQuestion
import all tls.Messages.Validation
import all tls.KeySchedule
import all tls.Messages.Session
import all tls.Wire
import all tls.Wire.Presentation

/-!
# Packet sizes of the actual adaptive signing policy

Each intermediate action is a signing request, disclosure or idle action.
For the terminal action use the lengths of the checked flight. The bounds
include the early failure and padding cases.
-/

namespace TlsAuthentication.Foundations.Signatures.Order
open Targets Targets.Recorder Composition Experiment Circuit Service
open Spec.TlsConn Spec.TlsClient Spec.Tlsext Spec.Tls13
open scoped Classical

variable {Ω S : Type} {d : Deployment Ω S} {plan : ServicePlan S}
  {en : Enrollment Ω} {q : Resources} {a : d.Attacker} {z : Advice d}
  {ω : Ω} {x : Observation}

@[expose] public def Packable (m : Oracle.Move) : Prop :=
  m.tag < 8 ∧ m.left.length < 2^16 ∧ m.right.length < 2^16

private theorem small : Packable idle := by unfold Packable idle; decide +kernel

private theorem content (suite : Suite) (bs : Bytes) :
    (signedContent (transcriptHash suite bs)).length < 2^16 := by
  change (List.replicate 64 (0x20 : UInt8) ++
      "TLS 1.3, server CertificateVerify".toUTF8.toList ++ [0] ++
      transcriptHash suite bs).length < _
  rw [List.length_append,List.length_append,List.length_append,List.length_replicate,
    List.length_singleton,transcriptHash,Vector.length_toList]
  rw [show "TLS 1.3, server CertificateVerify".toUTF8.toList.length = 33 by decide +kernel]
  have len : suite.hash.L < 256 := suite.hashLen_lt
  omega

private theorem issued {p : PublicInput} {id : Nat} {slot : Slot} {tape : Bytes}
    {m : Oracle.Move} (h : instruction plan p id slot tape = some m) : Packable m := by
  unfold instruction at h
  split at h <;> try contradiction
  obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨_,_⟩,_,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
  cases h
  exact ⟨tag_small _,content _ _,by exact (by decide : 0 < 2^16)⟩

private theorem request (srv : Server S) (plan : ServicePlan S) (s : S) (id : Nat)
    (packet : Bytes) : Packable (question srv plan s id packet) := by
  unfold question
  split
  · cases h : instruction _ _ _ _ _ with
    | none => exact small
    | some m => exact issued h
  · exact small

private theorem actions (srv : Server S) (plan : ServicePlan S) (sc : Script)
    (s : S) (log : List (Call × Result)) :
    ∀ row ∈ rows srv plan sc s log, Packable row.1 := by
  induction sc generalizing s log with
  | stop => simp [rows]
  | client cmd next ih =>
    cases log with
    | nil => simp [rows]
    | cons pair log =>
      obtain ⟨call,r⟩ := pair
      rw [rows]
      split
      · intro row mem
        rw [List.mem_singleton.mp mem]
        exact small
      · intro row mem
        rcases List.mem_cons.mp mem with rfl | later
        · exact small
        · exact ih r s log row later
  | corrupt key next ih =>
    rw [rows]
    intro row mem
    rcases List.mem_cons.mp mem with rfl | later
    · simp only [disclose]
      split
      · exact ⟨(by decide : 6 < 8),(by decide : 0 < 2^16),(by decide : 0 < 2^16)⟩
      · exact small
    · exact ih _ s log row later
  | server id packet next ih =>
    rw [rows]
    intro row mem
    rcases List.mem_cons.mp mem with rfl | later
    · exact request _ _ _ _ _
    · exact ih _ _ log row later

public theorem target_packable {last : Spec.TlsConn.State} {t : Trace} {b : Wire} {w : Flight}
    (cap : Captured (instrument actual) d.address (d.game.sample a ω) x last t b w)
    (allowed : (d.publicInput ω).Allows (d.publicInput ω).cfg.host w.key) (i : Nat) :
    Packable (target d plan a ω x w i) := by
  unfold target nextMove
  cases h : (calls d plan a ω x)[i]? with
  | none =>
    obtain ⟨tag,_,_,left,right,_⟩ := copies_verified cap (terminal_copies cap allowed)
    exact ⟨tag,left,right⟩
  | some row =>
    have mem := List.mem_of_getElem? h
    rcases List.mem_append.mp mem with real | padding
    · exact actions _ _ _ _ _ row real
    · rw [(List.mem_replicate.mp padding).2]; exact small

public theorem policy_packable (env : Conditional.Environment d plan en q) (hw : d.law.support ω)
    (hit : Cell d plan (instrument actual) q a z ω)
    (run : execute (spec d.address) (d.game.sample a ω).input = .done x) (i : Nat) :
    Packable (policy d plan a z i (wire (feed d plan a ω x i))) := by
  obtain ⟨fixed,_,v,done,yes,_,last,t,b,w,cap,allowed,_⟩ := hit
  obtain rfl := Spec.Partial.done.inj (run.symm.trans done)
  have trace : Recorded d plan a z ω x w := ⟨hw,fixed,run,yes,last,t,b,cap⟩
  rw [policy_eq env trace]
  exact target_packable cap allowed i

end TlsAuthentication.Foundations.Signatures.Order
