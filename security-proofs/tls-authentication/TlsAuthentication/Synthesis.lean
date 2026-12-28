module

public import TlsAuthentication.CircuitComposition
public import TlsAuthentication.Foundations.CaSynthesis
public import TlsAuthentication.Foundations.SignSynthesis
public import TlsAuthentication.Foundations.DrawDictionaryCost
public import TlsAuthentication.Foundations.ShareCasesSwitch

/-!
# Sufficient construction and size conditions for all four original reductions

Both routes give the full original Remaining structure. In particular
the caller may supply any recorder satisfying the original contract.
No recorder-to-recorder hypothesis or change to the games is required.
-/

namespace TlsAuthentication.Conditional
open Targets Foundations Spec.TlsConn
open Targets.Recorder (instrument actual)

variable {Ω S : Type} {d : Deployment Ω S} {plan : ServicePlan S} {en : Enrollment Ω}
  {q : Resources} {e : Advantages} {v : VerifiedImplementation d.address}

/-- These sufficient conditions concern implementations and their
sizes. The first two may be established by local input dependencies
and a scalar inequality. The last two require the remaining simulations. -/
public structure Synthesis (d : Deployment Ω S) (plan : ServicePlan S)
    (en : Enrollment Ω) (q : Resources) (e : Advantages) : Prop where
  authority : 0 < e.authority → 16384 * e.authority < 1 →
    ∀ a z i, i < 16384 →
      q.work < Authority.sparseCost q (Authority.edgeCount d plan en q a z i) →
      e.authority < (Authority.edgeCount d plan en q a z i : Rat) * keyMassLimit →
      Authority.Columns.Feasible d plan en q a z i
  signature : 0 < e.signature → e.signature < 1 → ∀ a z,
    q.work < Signatures.tableWork q (Signatures.rows d plan (instrument actual) q a z).length →
    e.signature < ((Signatures.rows d plan (instrument actual) q a z).length : Rat) * keyMassLimit →
    Signatures.Order.Synthesis.work d plan q a z ≤ q.work
  transcript : Origins.OtherOmissions d plan en q e
  session : Origins.ShareCases.RemainingPrograms d plan en q e

public theorem remaining_of_reductions
    (authority : Environment d plan en q → Authority.Residual d plan en q e.authority)
    (signing : Environment d plan en q →
      Signatures.Residual d plan en q (instrument actual) e.signature)
    (omission : Origins.OtherOmissions d plan en q e)
    (sessions : Origins.ShareCases.RemainingPrograms d plan en q e) :
    Remaining d plan en v q e := by
  refine ⟨origins d plan,recording d,?_,?_,?_,?_⟩
  · intro env ca errors r recOK
    exact Authority.authorization_of_residual env ca errors (authority env) v r recOK
  · intro env sig r recOK
    exact Signatures.transfer secret_agreement env.clock env.framing recOK
      (Signatures.signature_of_residual env sig (signing env) v)
  · intro env _ gen sig hash r recOK pki
    exact Origins.transcript_cases env gen sig hash (signing env) omission v recOK pki
  · intro env _ gen hash exchange schedule finished record r recOK
    exact Origins.ShareCases.sessions env recOK sessions gen hash exchange schedule finished record v

/-- The earlier four circuit obligations now suffice for the original
universally quantified recorder statements as well. -/
public theorem remaining_of_compilers (build : CircuitObligations d plan en q e) :
    Remaining d plan en v q e :=
  remaining_of_reductions
    (fun env pos small a z i hi cost mass =>
      (build.authority pos small a z i hi cost mass).covers env)
    (fun env pos small a z cost mass => (build.signature pos small a z cost mass).actual_covers env)
    build.transcript (fun small a xs direct => .inl (build.session small a xs direct))

public theorem remaining_of_synthesis (build : Synthesis d plan en q e) :
    Remaining d plan en v q e :=
  remaining_of_reductions
    (fun env pos small a z i hi cost mass =>
      ((build.authority pos small a z i hi cost mass).compiled env).covers env)
    (fun env => Signatures.Order.Synthesis.residual env build.signature)
    build.transcript build.session

public theorem complete_of_synthesis (witness : Realizable d plan en v)
    (build : ∀ q e relay, Instance d plan en v q e relay → Synthesis d plan en q e) :
    Complete d plan en v := by
  refine ⟨witness,?_⟩
  intro q e relay h
  exact full_from_six (remaining_of_synthesis (build q e relay h)) h

end TlsAuthentication.Conditional
