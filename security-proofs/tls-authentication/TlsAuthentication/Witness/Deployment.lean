module

public import TlsAuthentication.Witness.ConditionalSite
public import TlsAuthentication.Witness.KeySampling
import all Spec

/-!
# Specialization to signed certificates and the direct-flight server

The operational part and its shared-run consequence are proved without
invoking a primitive game. The example module discharges the template
checks. Key-counting and execution proofs remain open.
-/
namespace TlsAuthentication.Witness.Site.Direct
open Targets Foundations Calibration Composition Conditional Spec.TlsConn
attribute [local irreducible] law key secret sign credential publicKey Game.HostUse

/-- The issuer is fixed before the implementation, risk and delivery checks. -/
@[expose] public def issuedSite (t u : Issuance.Templates) (derive : Issuance.Derive) : Issuer :=
  selectIssuer (Issuance.candidate t id) (Issuance.candidate u derive)

variable {t u : Issuance.Templates} {derive : Issuance.Derive} {f : Front}
  {n m width : Nat}

local notation "I" => issuedSite t u derive
local notation "D" => deployment I (responder f)
local notation "P" => plan I (responder f)

variable {v : VerifiedImplementation (deployment (issuedSite t u derive) (responder f)).address}

/-- The two-candidate issuance policy permits any separated backup derivation. -/
public structure IssuerChecks (t u : Issuance.Templates) (derive : Issuance.Derive) : Prop where
  primary : Issuance.Checks t id
  other : Issuance.Checks u derive
  distinct : ∀ s, Spec.Ed25519.publicKey s ≠ Spec.Ed25519.publicKey (derive s)

public def inventory (ca : IssuerChecks t u derive) : InventoryFor I :=
  Issuance.selected t id u derive ca.primary ca.other ca.distinct

public theorem plain (ca : IssuerChecks t u derive) : Plain I :=
  HostUse.selected_plain (a := Issuance.candidate t id) (b := Issuance.candidate u derive)
    ca.distinct (Issuance.binds t id ca.primary) (Issuance.binds u derive ca.other)

public theorem roots (bound : KeySampling.PreimageBound) (ca : IssuerChecks t u derive) :
    RootFibers I :=
  KeySampling.roots_of_primary bound (a := Issuance.candidate t id)
    (b := Issuance.candidate u derive) (fun _ => rfl) ca.distinct
    (Issuance.binds t id ca.primary) (Issuance.binds u derive ca.other)

@[expose] public def program (h : Operational I f v n m width) : (D).Attacker :=
  relay I (responder f) (relayWidths n m width) (public_bound I h.certificates width)
    (by exact (show 191 ≤ 8192 by decide)) h.hi

/-- The full non-game side of the original instance, including delivery
on the original, unconditioned law and the original coverage budget. -/
public theorem non_game_fields (bound : KeySampling.PreimageBound)
    (ca : IssuerChecks t u derive) (h : Operational I f v n m width) :
    Environment D P (enrollment I) resources ∧
    (budget D v P resources errors).total ≤ maxRisk ∧
    Interoperates D (program h) minDelivery := by
  have valid := inventory ca
  have anchors := plain ca
  have localProof := local_interop I f anchors h.ready h.sizes h.client
  have capacity := (HostUse.connect_iff D (by exact (show 192 ≤ 256 by decide))
    (fun ω _ => anchors ω.1.1)).mpr h.entropy
  have env := environment I (responder f) valid (KeySampling.service bound) (roots bound ca)
    (selected I f h.ready) capacity
    (circuits_of_widths I _ valid h.certificates h.routing h.signing h.exchange)
  exact ⟨env, small I (responder f) v ((losses_iff anchors h.domain).mpr ⟨h.meter, h.loops⟩),
    interoperates_of_honest I _ (relayWidths n m width) (public_bound I h.certificates width)
      (by exact (show 191 ≤ 8192 by decide)) h.hi (show 2 ≤ 191 by decide) h.lo env.server
      (public_openings I _ localProof valid h.certificates h.hi)
      (ordinary_mass _ (normal_of_ordinary I _ localProof valid h.certificates h.lo h.hi))⟩

/-- No signature security, key-exchange security or other game is used to
get the same successful view on both sides of the implementation proof. -/
public theorem shared_without_games (bound : KeySampling.PreimageBound)
    (ca : IssuerChecks t u derive) (h : Operational I f v n m width) :
    let a := program h
    ∃ ω view, (D).law.support ω ∧
      execute (spec (D).address) ((D).game.sample a ω).input = .done view ∧
      execute v.impl ((D).game.sample a ω).input = .done view ∧
      Covered v ((D).game.sample a ω).input ∧
      (Call.connect, Result.ret 1) ∈ view.log ∧ Delivered ((D).game.log a ω view) view ∧
      Fresh ((D).publicInput ω) ((D).game.log a ω view) := by
  obtain ⟨_, price, live⟩ := non_game_fields bound ca h
  exact covered_success feasible_arithmetic.1 price live

/-- This iff concerns the specified resources, errors and relay only. -/
public theorem instance_iff_eight (bound : KeySampling.PreimageBound)
    (ca : IssuerChecks t u derive) (h : Operational I f v n m width) :
    Instance D P (enrollment I) v resources errors (program h) ↔ Eight I f := by
  refine ⟨fun built => (games_iff I f).mpr built.primitives, fun games => ?_⟩
  obtain ⟨env, price, live⟩ := non_game_fields bound ca h
  exact ⟨env, (games_iff I f).mp games, price, live⟩

public theorem realizable_from_templates (bound : KeySampling.PreimageBound)
    (ca : IssuerChecks t u derive) (h : Operational I f v n m width) (games : Eight I f) :
    Realizable D P (enrollment I) v :=
  ⟨resources, errors, program h, (instance_iff_eight bound ca h).mpr games⟩

end TlsAuthentication.Witness.Site.Direct
