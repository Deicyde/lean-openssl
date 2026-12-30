module

public import TlsAuthentication.Foundations.SignObsReduction
import all TlsAuthentication.Foundations.SignOnline
import all TlsAuthentication.Foundations.SignSynthesisRound
import all TlsAuthentication.Foundations.SignSource

/-! # Application to the original whole-cell construction

On a fixed advice cell, every queried function now has a specific
definition on the live input. No assumptions about an order of slots,
a fixed transcript width, or how many service operations take place
are needed for the semantic part.
-/

namespace TlsAuthentication.Foundations.Signatures.Order.Observed
open Targets Circuit Authority.Lookup BitsTest
open Online (Supported live needed)

variable {Ω S : Type} {d : Deployment Ω S} {plan : ServicePlan S} {en : Enrollment Ω}
  {q : Resources} {a : d.Attacker} {z : Advice d} {depth base width : Nat}

variable {A : Type} {src : A → Bits} {m : A → Oracle.Move} {idx : A → Nat} {code : Code}

variable {row : A → Supported d plan q a z} {i : Nat}
open Experiment Targets.Recorder
open Spec.TlsConn (VerifiedImplementation)

variable {r : Recorder} {e : Advantages} {v : VerifiedImplementation d.address}
  {ε : Rat} {flag : Bool}


public theorem covers (env : Conditional.Environment d plan en q)
    (cap : Funded d.limits q depth base)
    (ok : ¬ Failure (id : Supported d plan q a z → _) depth base) :
    Covers d plan en q (instrument actual) a z := by
  obtain ⟨asks,last⟩ := instructions env cap ok
  obtain ⟨p,price,len,questions,out⟩ := player env cap asks last
  apply Source.play env p price len
  · intro ω hw hit x run i c found
    have same := questions ⟨ω,hw,hit⟩ i c found
    simp only [id_eq,needed,live,Synthesis.tape_eq i hit run] at same
    exact same
  intro ω hw hit x run
  have same := out ⟨ω,hw,hit⟩
  simp only [id_eq,needed,live,Synthesis.tape_eq _ hit run] at same
  exact same

public theorem residual_or_conflict (env : Conditional.Environment d plan en q) (ε : Rat) :
    Residual d plan en q (instrument actual) ε ∨
    (0 < ε ∧ ε < 1 ∧ ∃ (a : d.Attacker) (z : Advice d),
      q.work < tableWork q (Signatures.rows d plan (instrument actual) q a z).length ∧
      ε < ((Signatures.rows d plan (instrument actual) q a z).length : Rat) * keyMassLimit ∧
      Hard (id : Supported d plan q a z → _)) := by
  apply Classical.or_iff_not_imp_right.mpr
  intro no pos small a z cost weight
  apply Classical.byContradiction
  intro fail
  exact no ⟨pos,small,a,z,cost,weight,fun _ _ paid =>
    Classical.byContradiction fun ok => fail (covers env paid ok)⟩

end TlsAuthentication.Foundations.Signatures.Order.Observed
