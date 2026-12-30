module

public import TlsAuthentication.Foundations.SignObsFull
public import TlsAuthentication.Foundations.SignGatesReduction
import all TlsAuthentication.Foundations.SignOnline
import all TlsAuthentication.Foundations.SignSynthesisRound
import all TlsAuthentication.Foundations.SignSource

/-!
# The exact residual obligation shared by signing and transcript binding

Cover an entire advice cell with one player compiled from the public
component computation. Failure requires a single heavy cell resistant
to every funded allocation for every valid component choice.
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


open Authority.Machine (Components Responds)

public theorem measured_covers (env : Conditional.Environment d plan en q)
    {codes : Components} (ex : Responds codes.exchange) (routes : RoutesAtVisits d plan codes)
    (cap : Priced d.limits q depth base)
    (ok : ComputableFields codes (id : Supported d plan q a z → _) depth base) :
    Covers d plan en q (instrument actual) a z := by
  obtain ⟨asks,last⟩ := priced_instructions env ex routes cap ok
  obtain ⟨p,price,len,questions,out⟩ := measured_player env cap.2.2 asks last
  apply Source.play env p price len
  · intro ω hw hit x run i c found
    have same := questions ⟨ω,hw,hit⟩ i c found
    simp only [id_eq,needed,live,Synthesis.tape_eq i hit run] at same
    exact same
  intro ω hw hit x run
  have same := out ⟨ω,hw,hit⟩
  simp only [id_eq,needed,live,Synthesis.tape_eq _ hit run] at same
  exact same

public theorem residual_or_unwired (env : Conditional.Environment d plan en q) (ε : Rat) :
    Residual d plan en q (instrument actual) ε ∨
    (0 < ε ∧ ε < 1 ∧ ∃ (a : d.Attacker) (z : Advice d),
      q.work < tableWork q (Signatures.rows d plan (instrument actual) q a z).length ∧
      ε < ((Signatures.rows d plan (instrument actual) q a z).length : Rat) * keyMassLimit ∧
      Hard (id : Supported d plan q a z → _) ∧
      ∀ codes : Components, codes.Fits q.endpoint → Responds codes.exchange →
        RoutesAtVisits d plan codes → ∀ depth base, Priced d.limits q depth base →
        ¬ ComputableFields codes (id : Supported d plan q a z → _) depth base) := by
  apply Classical.or_iff_not_imp_right.mpr
  intro no pos small a z cost weight
  apply Classical.byContradiction
  intro fail
  refine no ⟨pos,small,a,z,cost,weight,?_,?_⟩
  · exact fun _ _ paid => Classical.byContradiction fun ok => fail (covers env paid ok)
  exact fun _ _ ex routes _ _ cap ok => fail (measured_covers env ex routes cap ok)

public theorem residual_scheduled (env : Conditional.Environment d plan en Calibration.resources)
    (network : d.limits = Calibration.network)
    (build : 0 < ε → ε < 1 → ∀ (a : d.Attacker) (z : Advice d),
      Calibration.resources.work <
        tableWork Calibration.resources (Signatures.rows d plan (instrument actual) Calibration.resources a z).length →
      ε < ((Signatures.rows d plan (instrument actual) Calibration.resources a z).length : Rat) * keyMassLimit →
      Hard (id : Supported d plan Calibration.resources a z → _) →
      ∀ codes : Components, codes.Fits (2^40) → Responds codes.exchange →
        RoutesAtVisits d plan codes →
        ScheduledPlayer codes (id : Supported d plan Calibration.resources a z → _)) :
    Residual d plan en Calibration.resources (instrument actual) ε := by
  rcases residual_or_unwired env ε with done | ⟨pos,small,a,z,cost,weight,hard,failed⟩
  · exact done
  obtain ⟨codes,ok,ex,routes⟩ := routes_exist env
  have ready := build pos small a z cost weight hard codes ok ex routes
  obtain ⟨_,_,cap,valid⟩ := (ready.wiring ok network).paid network
  exact (failed _ ok ex routes _ _ cap valid).elim

end TlsAuthentication.Foundations.Signatures.Order.Observed
