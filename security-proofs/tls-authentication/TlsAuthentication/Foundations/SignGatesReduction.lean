module

public import TlsAuthentication.Foundations.SignGatesBudget
import all TlsAuthentication.Foundations.SignRunHead
import all TlsAuthentication.Foundations.SignObsFields
import all TlsAuthentication.Foundations.SignObsCompile
import all TlsAuthentication.Foundations.SignBitsFields
import all TlsAuthentication.Foundations.SignBitsLogic
import all TlsAuthentication.Foundations.SignBitsClamp
import all TlsAuthentication.Foundations.SignOnlineBill

/-! # Where the two signing reductions still need wiring -/

namespace TlsAuthentication.Foundations.Signatures.Order.Observed
open Targets Circuit Authority.Lookup BitsTest
open Authority.Machine (Components Responds compute_suffix gate_count_fee trim_prefix)
open Authority.Packet.Fragments (fee)
open Online (Supported live needed)

variable {Ω S A : Type} {d : Deployment Ω S} {plan : ServicePlan S} {en : Enrollment Ω}
  {q : Resources} {a : d.Attacker} {z : Advice d} {depth base i : Nat}
  {row : A → Supported d plan q a z} {codes : Components}

open Spec.TlsConn (VerifiedImplementation)
variable {ε : Rat} {flag : Bool} {r : Recorder} {e : Advantages}

/-- Every choice of the public circuits is tested against the same
family. The family, including its independent advice, may be chosen
after fixing the original network program. -/
@[expose] public def Unwired (d : Deployment Ω S) (plan : ServicePlan S) (en : Enrollment Ω)
    (q : Resources) (ε : Rat) (a : d.Attacker) (flag : Bool) :=
  ∃ (z : Advice d) (xs : List (Branch d plan q a z flag)),
    Credit.CellExcess d plan en q ε a z flag ∧ Minimal en ε xs ∧ Hard (liftRow ∘ xs.get) ∧
    ∀ codes : Components, codes.Fits q.endpoint → Responds codes.exchange →
      RoutesAtVisits d plan codes → ∀ depth base, Priced d.limits q depth base →
      ¬ ComputableFields codes (liftRow ∘ xs.get) depth base

public theorem need_or_unwired (env : Conditional.Environment d plan en q)
    (game : SignatureSecurity d.game plan.signCoins plan.slots (q.limits d.limits.rounds) ε)
    (a : d.Attacker) (flag : Bool) :
    d.law.probability (Credit.Need d q a flag) ≤ ε ∨ Unwired d plan en q ε a flag := by
  rcases need_or_conflict env game a flag with done | ⟨z,xs,cell,small,hard⟩
  · exact .inl done
  refine .inr ⟨z,xs,cell,small,hard,?_⟩
  intro codes _ ex routes depth base paid ready
  obtain ⟨asks,last⟩ := priced_instructions env ex routes paid ready
  exact Rat.not_le.mpr small.1 (measured_mass env game paid.2.2 asks last)

public theorem signature_or_unwired (env : Conditional.Environment d plan en q)
    (game : SignatureSecurity d.game plan.signCoins plan.slots
      (q.limits d.limits.rounds) e.signature)
    (v : VerifiedImplementation d.address) (hr : Recording d r) :
    d.game.SignatureBound r (budget d v plan q e) ∨
      ∃ a, Unwired d plan en q e.signature a false := by
  by_cases bad : ∃ a, Unwired d plan en q e.signature a false
  · exact .inr bad
  exact .inl (Credit.signature env v hr fun a =>
    (need_or_unwired env game a false).resolve_right (fun u => bad ⟨a,u⟩))

public theorem transcript_or_unwired (env : Conditional.Environment d plan en q)
    (game : SignatureSecurity d.game plan.signCoins plan.slots
      (q.limits d.limits.rounds) e.signature)
    (v : VerifiedImplementation d.address) (hr : Recording d r)
    (pki : d.game.AuthorizationBound r (budget d v plan q e))
    (older : Origins.OmissionEstimate d (Recorder.instrument Recorder.actual) q e) :
    d.game.TranscriptBound r (budget d v plan q e) ∨
      ∃ a, Unwired d plan en q e.signature a true := by
  by_cases bad : ∃ a, Unwired d plan en q e.signature a true
  · exact .inr bad
  exact .inl (Credit.transcript env pki hr (fun a =>
    (need_or_unwired env game a true).resolve_right (fun u => bad ⟨a,u⟩)) older)

public theorem Unwired.calibrated (env : Conditional.Environment d plan en Calibration.resources)
    (network : d.limits = Calibration.network)
    (failure : Unwired d plan en Calibration.resources ε a flag) :
    ∃ (z : Advice d) (xs : List (Branch d plan Calibration.resources a z flag)),
      Credit.CellExcess d plan en Calibration.resources ε a z flag ∧ Minimal en ε xs ∧
      Hard (liftRow ∘ xs.get) ∧
      ∃ codes : Components, codes.Fits (2^40) ∧ Responds codes.exchange ∧
        RoutesAtVisits d plan codes ∧ ¬ ScheduledPlayer codes (liftRow ∘ xs.get) := by
  obtain ⟨z,xs,cell,small,hard,fail⟩ := failure
  obtain ⟨codes,ok,ex,routes⟩ := routes_exist env
  refine ⟨z,xs,cell,small,hard,codes,ok,ex,routes,?_⟩
  intro ready
  obtain ⟨_,_,paid,fields⟩ := (ready.wiring ok network).paid network
  exact fail codes ok ex routes _ _ paid fields

end TlsAuthentication.Foundations.Signatures.Order.Observed
