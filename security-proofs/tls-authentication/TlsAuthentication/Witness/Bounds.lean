module

public import TlsAuthentication.Witness.Certificates
public import TlsAuthentication.Witness.Responder

/-!
# A sufficient set of remaining obligations for the fixed profile

We use the existing numerical example as one explicit target. No assertion
that the algorithms attain those rates is made. The two exceptional masses
are bounded on the actual experiment, one network program at a time.
-/

namespace TlsAuthentication.Witness
open Targets Foundations Composition Conditional Spec.TlsConn

private theorem fold_member (xs : List Nat) (start : Nat) :
    xs.foldl Nat.max start = start ∨ xs.foldl Nat.max start ∈ xs := by
  induction xs generalizing start with
  | nil => exact .inl rfl
  | cons x xs ih =>
    rw [List.foldl_cons]
    rcases ih (Nat.max start x) with h | h
    · rw [h]
      rcases Nat.le_total start x with le | le
      · exact .inr (List.mem_cons.mpr (.inl (Nat.max_eq_right le)))
      · exact .inl (Nat.max_eq_left le)
    · exact .inr (List.mem_cons_of_mem _ h)

/-- Pass from a bound for every network program to the measured supremum.
There is no independence assumption on the bad events. -/
public theorem worst_le {Ω S : Type} (d : Deployment Ω S) (E : d.Attacker → Ω → Prop)
    {bound : Rat} (pos : 0 ≤ bound)
    (each : ∀ a, d.law.probability (E a) ≤ bound) : worst d E ≤ bound := by
  classical
  let L := (List.range (d.law.total + 1)).filter fun m =>
    decide (∃ c : d.Attacker, d.law.mass (E c) = m)
  change (L.foldl Nat.max 0 : Nat) / (d.law.total : Rat) ≤ bound
  rcases fold_member L 0 with h | h
  · rw [h, show ((0 : Nat) : Rat) = 0 by rfl, Rat.div_def, Rat.zero_mul]
    exact pos
  · obtain ⟨a, eq⟩ := of_decide_eq_true (List.mem_filter.mp h).2
    rw [← eq]
    exact each a

namespace Site
attribute [local irreducible] law privateLaw bytes key secret Game.HostUse


variable (issue : Issuer) (r : Responder)

open Calibration

/-- The service tape really costs 96 bytes on every state. -/
public theorem service_length (ω : Tape) :
    (serviceTape (deployment issue r) (plan issue r) ω).length = 96 := by
  change (([0] : List Nat).flatMap fun _ => (initial ω.1).coins.val ++ []).length = 96
  simpa using (initial ω.1).coins.property

/-- The remaining size proof concerns the public and exposed inputs and
the actual endpoint circuits. The protocol counts are computed here. -/
public structure Circuits : Prop where
  /-- The authority input depends only on the seed. Empty service and host
  tapes here are placeholders erased by this projection, never TLS inputs. -/
  material : ∀ seed : Bytes, seed.length = 64 →
    (authorityInput (deployment issue r).game (enrollment issue).book
      ((seed, []), [])).length + 96 ≤ resources.endpoint
  route : Cost.Routing (deployment issue r) (plan issue r) resources.endpoint
  signing : Cost.Signing (deployment issue r) (enrollment issue) resources.endpoint
  exchange : Cost.Exchange resources.endpoint

public theorem adequate (c : Circuits issue r) :
    Adequate (deployment issue r) (plan issue r) (enrollment issue) resources where
  size := {
    positive := by decide +kernel
    sessions := by change 0 < 1 ∧ 1 ≤ resources.endpoint; decide +kernel
    network := dimensions.2.1
    host := dimensions.2.2.1
    material := by
      intro ω hw
      rw [service_length]
      exact c.material ω.1.1 ((support ω).mp hw).1.1
    routing := c.route
    signing := c.signing }
  exchange := c.exchange
  traffic := Nat.le_refl _
  depth := Nat.le_refl _
  simulation := dimensions.2.2.2.1
  draws := dimensions.2.2.2.2.1
  drawWork := dimensions.2.2.2.2.2.1
  shares := fun _ _ => Nat.le_succ 1

public theorem environment (valid : InventoryFor issue) (service : ServiceFibers)
    (roots : RootFibers issue) (selected : SelectedFlight issue r)
    (capacity : (deployment issue r).game.HostUse) (cost : Circuits issue r) :
    Environment (deployment issue r) (plan issue r) (enrollment issue) resources :=
  ⟨clock issue r, capacity, registered issue r (leaf_key issue valid),
    independent issue r, randomized issue r service roots, framing issue r, trust issue r valid,
    honest issue r selected, adequate issue r cost⟩

private theorem add_bounds {a b c z : Rat} (p : a ≤ b) (q : c ≤ z) : a+c ≤ b+z :=
  Rat.le_trans (Rat.add_le_add_right.mpr p) (Rat.add_le_add_left.mpr q)

@[expose] public def allowance : Rat := 1 / 2^50

public theorem price_bound (x y : Rat) (hx : x ≤ allowance) (hy : y ≤ allowance) :
    (price 1 resources.shares (attempts network) errors x y).total ≤ maxRisk := by
  have arithmetic :
      (price 1 resources.shares (attempts network) errors allowance allowance).total ≤ maxRisk := by
    decide +kernel
  refine Rat.le_trans ?_ arithmetic
  exact add_bounds (add_bounds (add_bounds
    (add_bounds (Rat.add_le_add_left.mpr
      (Rat.mul_le_mul_of_nonneg_left hx (by decide : (0 : Rat) ≤ 2)))
      (Rat.add_le_add_left.mpr hx))
    (Rat.add_le_add_left.mpr hx)) (Rat.add_le_add_left.mpr hx)) hy

variable (v : VerifiedImplementation (deployment issue r).address)

/-- Failures outside the implementation domain and overlong draw traces
remain separate, and both use the full class of network programs. -/
public structure Losses : Prop where
  draws : ∀ a, law.probability (Meter.Overrun (deployment issue r) resources.draws a) ≤ allowance
  outside : ∀ a, law.probability (fun ω =>
    ¬ Covered v ((deployment issue r).game.sample a ω).input) ≤ allowance

public theorem small (h : Losses issue r v) :
    (budget (deployment issue r) v (plan issue r) resources errors).total ≤ maxRisk := by
  have pos : 0 ≤ allowance := by decide +kernel
  exact price_bound _ _ (worst_le (deployment issue r) _ pos h.draws)
    (worst_le (deployment issue r) (fun a ω =>
      ¬ Covered v ((deployment issue r).game.sample a ω).input) pos h.outside)

end Site
end TlsAuthentication.Witness
