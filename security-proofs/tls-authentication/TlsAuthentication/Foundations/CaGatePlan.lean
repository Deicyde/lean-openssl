module

public import TlsAuthentication.Foundations.CaGateSigner
import all TlsAuthentication.Foundations.CaExecPlan
import all TlsAuthentication.Foundations.CaExecRun
import all TlsAuthentication.Foundations.SampledAuthority
import all TlsAuthentication.Foundations.Randomness
import all TlsAuthentication.Targets.Adversary
import all TlsAuthentication.Targets.Game
import all TlsAuthentication.Composition

/-! # Replacing every invocation of the service signer

The same code works for every slot, every reachable request, every
continuation and every supported enrollment. The correspondence
includes the entire adaptive plan, before running the client on it.
-/

namespace TlsAuthentication.Foundations.Authority.Machine
open Targets Composition Experiment Circuit Spec.TlsConn Spec.Tlsext Signatures.Order
open Service (Slot Draft)
variable {Ω S : Type} {d : Deployment Ω S} {plan : ServicePlan S} {en : Enrollment Ω}
  {q : Resources} {u : Ω} {a : d.Attacker} {z : Advice d} {width id : Nat}
  {sign : Signer} {cred : Key → Option Bytes} {p : PublicInput} {c : Cost.Code}
  {tape coins packet : Bytes} {slot : Slot} {m : Oracle.Move}


@[expose] public def FullSlots (plan : ServicePlan S) (tape : Bytes) (width : Nat) :=
  ∀ i, i < plan.slots → (parts tape width i).2.length = width

public theorem service_widths (h : IndependentCoins d plan en) (hu : d.law.support u) :
    FullSlots plan (serviceTape d plan u) en.signWidth := by
  intro i hi
  rw [parts_eq h hu hi]
  exact (h.lengths u hu i hi).2

public theorem Implements.plan_eq (impl : Implements c sign cred width)
    (full : FullSlots plan tape width) (sc : Script) (slots : Nat → Service.Slot) :
    simulatePlan plan (signer c) p cred tape width sc slots =
      simulatePlan plan sign p cred tape width sc slots := by
  induction sc generalizing slots with
  | stop => rfl
  | corrupt key next ih =>
    rw [simulatePlan,simulatePlan]
    exact ih _ slots
  | server i packet next ih =>
    rw [simulatePlan,simulatePlan]
    rw [impl.response_eq (full i)]
    exact ih _ _
  | client cmd next ih =>
    rw [simulatePlan,simulatePlan]
    congr 1
    funext r
    split
    · rfl
    exact ih _ slots

public theorem Implements.client {addr : Vector UInt8 4} {l : Limits}
    (impl : Implements c sign cred width) (full : FullSlots plan tape width)
    (program : Program) (grid : Observed.Grid l) :
    runClient addr l plan (signer c) program width tape grid p cred =
      runClient addr l plan sign program width tape grid p cred := by
  unfold runClient
  dsimp only
  rw [impl.plan_eq full]

@[expose] public def SigningCode (d : Deployment Ω S) (en : Enrollment Ω)
    (q : Resources) (c : Cost.Code) : Prop :=
  c.size ≤ q.endpoint ∧ ∀ u, d.law.support u →
    Implements c d.server.sign (d.server.credential (d.initial u)) en.signWidth

public theorem SigningCode.same_certificate (hc : SigningCode d en q c)
    (env : Conditional.Environment d plan en q) (hu : d.law.support u)
    (fixed : advice d plan u = z) (program : Program) :
    certificate d.address d.limits plan (signer c) program en.signWidth z.1 z.2
      (authorityInput d.game en.book u) =
    certificate d.address d.limits plan d.server.sign program en.signWidth z.1 z.2
      (authorityInput d.game en.book u) := by
  subst z
  rw [certificate,certificate,read_input_exact env hu]
  dsimp only [advice]
  rw [(hc.2 u hu).client (service_widths env.coins hu)]

end TlsAuthentication.Foundations.Authority.Machine
