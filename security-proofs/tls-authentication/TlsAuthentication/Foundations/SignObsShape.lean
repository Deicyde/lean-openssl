module

public import TlsAuthentication.Foundations.SignBitsReduction
import all TlsAuthentication.Foundations.SignGeneralQuestion
import all TlsAuthentication.Foundations.SignSynthesis
import all TlsAuthentication.Foundations.Service
import all tls.Messages.Validation
import all tls.Messages.Session
import all tls.Wire
import all tls.Wire.Presentation
import all tls.KeySchedule

/-! # Message length at precisely the positions that use it

Idle and disclosure queries do not inspect any message. Every other
query has a CertificateVerify body. The terminal answer has a body
and selects one of the six actual signature schemes. This removes any
need to compute an extra activity bit on the simulated transcript.
-/

namespace TlsAuthentication.Foundations.Signatures.Order.Observed
open Targets Circuit Authority.Lookup BitsTest
open Online (Supported live needed)

variable {Ω S : Type} {d : Deployment Ω S} {plan : ServicePlan S} {en : Enrollment Ω}
  {q : Resources} {a : d.Attacker} {z : Advice d} {depth base width : Nat}

variable {A : Type} {src : A → Bits} {m : A → Oracle.Move} {idx : A → Nat} {code : Code}


open Composition Experiment Targets.Recorder Spec.TlsConn Spec.TlsClient Spec.Tlsext Service

@[expose] public def UsesBody (m : Oracle.Move) := m.tag ≠ 7 ∧ m.tag ≠ 6

private theorem issued {p : PublicInput} {id : Nat} {slot : Slot} {tape : Bytes}
    {m : Oracle.Move}
    (h : Order.instruction plan p id slot tape = some m) : m.left ≠ [] := by
  unfold Order.instruction at h
  split at h <;> try contradiction
  obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨_,_⟩,_,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨suite,hs,h⟩ := Option.bind_eq_some_iff.mp h
  cases h
  exact List.cons_ne_nil _ _

private theorem service (s : S) (srv : Server S) (id : Nat) (packet : Bytes)
    (used : UsesBody (question srv plan s id packet)) :
    (question srv plan s id packet).left ≠ [] := by
  unfold question at used ⊢
  split
  · rename_i hit
    rw [ite_eq_left hit] at used
    cases h : Order.instruction _ _ _ _ _ with
    | none => rw [h] at used; exact (used.1 rfl).elim
    | some op => exact issued h
  rename_i miss
  rw [ite_eq_right miss] at used
  exact (used.1 rfl).elim

public theorem query_body (env : Conditional.Environment d plan en q)
    {i : Nat} (hi : i < a.val.length) (u : Supported d plan q a z)
    (used : UsesBody (needed i u)) : (needed i u).left ≠ [] := by
  obtain ⟨ω,hw,hit⟩ := u
  obtain ⟨x,run,_⟩ := hit.2.2
  rw [needed,live,Synthesis.tape_eq _ hit run] at used ⊢
  change UsesBody (Source.atRound d plan a z ω x i) at used
  change (Source.atRound d plan a z ω x i).left ≠ []
  have atI := List.getElem?_eq_getElem hi
  cases pos : (Source.positions d a ω x)[i]? with
  | none =>
    rw [Source.after_cut env hw hit run atI pos] at used
    exact (used.1 rfl).elim
  | some f =>
    obtain ⟨reply,step,_⟩ := Source.actual env hw hit run atI pos
    generalize eq : Source.atRound d plan a z ω x i = op at step used ⊢
    cases step with
    | client => exact (used.1 rfl).elim
    | server => exact service _ _ _ _ used
    | reveal g tag found =>
      split at used
      · exact (used.2 rfl).elim
      exact (used.1 rfl).elim

public theorem terminal_body (env : Conditional.Environment d plan en q)
    (u : Supported d plan q a z) :
    UsesBody (needed a.val.length u) ∧ (needed a.val.length u).left ≠ [] := by
  obtain ⟨ω,hw,hit⟩ := u
  have cell := hit
  obtain ⟨fixed,_,x,run,yes,_,last,t,b,w,cap,allow,_⟩ := hit
  have trace : Recorded d plan a z ω x w := ⟨hw,fixed,run,yes,last,t,b,cap⟩
  rw [needed,live,Synthesis.tape_eq _ cell run]
  obtain ⟨_,_,len,_,_,_,_,_,_,alg,_⟩ := copies_verified cap (policy_final env trace allow)
  refine ⟨⟨fun e => ?_, fun e => ?_⟩,?_⟩
  · rw [e] at alg; contradiction
  · rw [e] at alg; contradiction
  intro empty
  rw [empty,List.length_nil] at len
  omega

public theorem has_body (env : Conditional.Environment d plan en q)
    {i : Nat} (hi : i ≤ a.val.length) (u : Supported d plan q a z)
    (used : UsesBody (needed i u)) :
    (needed i u).left.length = 130 ∨ (needed i u).left.length = 146 := by
  refine (Online.format_needed env hi u).length.resolve_left ?_
  intro zero
  have empty := List.eq_nil_of_length_eq_zero zero
  rcases Nat.lt_or_eq_of_le hi with lt | rfl
  · exact query_body env lt u used empty
  exact (terminal_body env u).2 empty

end TlsAuthentication.Foundations.Signatures.Order.Observed
