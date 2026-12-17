module

public import TlsAuthentication.Contract
public import TlsAuthentication.Witness.Uniform

/-!
# Necessary primitive bounds for any deployment witness

The security games here are fixed independently of the deployment. No
choice of network law, certificate policy, or implementation can establish
`Realizable` without also proving the following quantitative consequences.
These implications do not establish their premises or any attack.
-/

namespace TlsAuthentication.Witness
open Targets Foundations Conditional Spec.TlsConn

variable {Ω S : Type} {d : Deployment Ω S} {plan : ServicePlan S} {en : Enrollment Ω}
  {v : VerifiedImplementation d.address} {q : Resources} {e : Advantages}
  {relay : d.Attacker}

/-- The network and simulation floors alone imply a billion description
bits of primitive work, irrespective of the chosen service algorithms. -/
public theorem work_lower (h : Adequate d plan en q) : 2^30 ≤ q.work := by
  have ht := h.traffic
  have hd := h.depth
  have hn := h.size.network
  exact Nat.le_trans (by decide : 2^30 ≤ (2^24 + 64 + 1) * 65)
    (Nat.le_trans (Nat.mul_le_mul (by omega : 2^24 + 64 + 1 ≤ q.endpoint)
      (by omega : 65 ≤ d.limits.rounds + 1)) h.simulation)

private theorem add_le {a b c z : Rat} (p : a ≤ b) (r : c ≤ z) : a + c ≤ b + z :=
  Rat.le_trans (Rat.add_le_add_right.mpr p) (Rat.add_le_add_left.mpr r)

private theorem below_left {a b : Rat} (h : 0 ≤ b) : a ≤ a + b := by
  simpa only [Rat.add_zero] using (Rat.add_le_add_left (c := a)).mpr h

private theorem below_right {a b : Rat} (h : 0 ≤ a) : b ≤ a + b := by
  simpa only [Rat.zero_add] using (Rat.add_le_add_right (c := b)).mpr h

private theorem mul_le {a b c z : Rat} (x : 0 ≤ a) (y : 0 ≤ z)
    (p : a ≤ b) (r : c ≤ z) : a*c ≤ b*z :=
  Rat.le_trans (Rat.mul_le_mul_of_nonneg_left r x) (Rat.mul_le_mul_of_nonneg_right p y)

/-- Keep only the transcript hash, Finished and record losses, discarding
nonnegative terms. The factor on the latter two is conservative even with
one active slot, one initial share and the smallest allowed traffic class. -/
public theorem necessary_price (size : Adequate d plan en q) (h : e.Nonnegative)
    (impl : VerifiedImplementation d.address) :
    4 * e.hash + 2^25 * (e.finished + e.record) ≤ (budget d impl plan q e).total := by
  obtain ⟨hg,ha,hs,hh,hx,hk,hf,hr⟩ := h
  have wi := worst_nonneg d (Meter.Overrun d q.draws)
  have ca : 0 ≤ e.issuance := Rat.mul_nonneg (by decide) ha
  have two : (0 : Rat) ≤ 2 := by decide
  have ht : 2 * e.hash ≤ (budget d impl plan q e).transcript :=
    Rat.le_trans (below_right (Rat.add_nonneg (Rat.add_nonneg ca hs) hg))
      (below_left (Rat.mul_nonneg two wi))
  have hp : 2 * e.hash ≤ (budget d impl plan q e).transcript +
      (budget d impl plan q e).pki + (budget d impl plan q e).signature :=
    Rat.le_trans ht (Rat.le_trans (below_left (Rat.add_nonneg ca wi))
      (below_left (Rat.add_nonneg hs wi)))
  have slot : (1 : Rat) ≤ plan.slots := Rat.natCast_le_natCast.mpr size.size.sessions.1
  obtain ⟨ω, hw⟩ := d.law.exists_support
  have shares := size.shares ω hw
  have pos := List.length_pos_iff.mpr (d.publicInput ω).cfg.keyShareGroups_sublist.1
  have count : (2 : Rat) ≤ ((q.shares + 1 : Nat) : Rat) :=
    Rat.natCast_le_natCast.mpr (show 2 ≤ q.shares + 1 by omega)
  have tests : (699051 : Rat) ≤ attempts d.limits := by
    have ht' := size.traffic
    exact Rat.natCast_le_natCast.mpr (show 699051 ≤ attempts d.limits by unfold attempts; omega)
  have instances := mul_le (by decide +kernel : (0 : Rat) ≤ 12*1) Rat.natCast_nonneg
    (Rat.mul_le_mul_of_nonneg_left slot (by decide +kernel : (0 : Rat) ≤ 12)) count
  have testCost := Rat.mul_le_mul_of_nonneg_right
    (Rat.mul_le_mul_of_nonneg_left tests two) (Rat.add_nonneg hf hr)
  have lower := mul_le (by decide +kernel : (0 : Rat) ≤ 12*1*2)
    (Rat.add_nonneg (Rat.add_nonneg hx hk)
      (Rat.mul_nonneg (Rat.mul_nonneg two Rat.natCast_nonneg) (Rat.add_nonneg hf hr)))
    instances (Rat.le_trans testCost (below_right (Rat.add_nonneg hx hk)))
  rw [← Rat.mul_assoc] at lower
  have cheap := Rat.mul_le_mul_of_nonneg_right
    (by decide +kernel : (2:Rat)^25 ≤ 12*1*2*(2*699051)) (Rat.add_nonneg hf hr)
  have term : 2 * e.hash + 2^25 * (e.finished + e.record) ≤
      e.link plan.slots q.shares (attempts d.limits) := by
    unfold Advantages.link
    dsimp only
    refine Rat.le_trans (add_le (below_right hg) (Rat.le_trans cheap lower)) (below_left ?_)
    rw [Rat.div_def]
    exact Rat.mul_nonneg (Rat.mul_nonneg Rat.natCast_nonneg Rat.natCast_nonneg)
      (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.pow_pos (by decide))))
  rw [show (4:Rat) = 2+2 by decide +kernel, Rat.add_mul, Rat.add_assoc]
  exact Rat.le_trans (add_le hp (Rat.le_trans term (below_left wi)))
    (below_left (worst_nonneg d _))

public theorem hash_price (h : Instance d plan en v q e relay) : e.hash ≤ 1 / 2^34 := by
  have le := Rat.le_trans (necessary_price h.environment.cost h.primitives.errors v) h.small
  obtain ⟨_,_,_,_,_,_,hf,hr⟩ := h.primitives.errors
  apply Rat.le_of_mul_le_mul_left _ (by decide : (0:Rat) < 4)
  exact Rat.le_trans (below_left (Rat.mul_nonneg (by decide +kernel : (0:Rat) ≤ 2^25)
    (Rat.add_nonneg hf hr))) (Rat.le_trans le (by decide +kernel))

public theorem channel_price (h : Instance d plan en v q e relay) :
    e.finished + e.record ≤ 1 / 2^57 := by
  have le := Rat.le_trans (necessary_price h.environment.cost h.primitives.errors v) h.small
  have hh := h.primitives.errors.2.2.2.1
  apply Rat.le_of_mul_le_mul_left _ (by decide +kernel : (0:Rat) < 2^25)
  exact Rat.le_trans (below_right (Rat.mul_nonneg (by decide : (0:Rat) ≤ 4) hh))
    (Rat.le_trans le (by decide +kernel))

/-- Collision resistance for the pinned fresh-prefix game is necessary even
if the deployment fixes a single cipher suite or uses the reference itself. -/
public theorem hash_required (real : Realizable d plan en v) :
    TranscriptHashSecurity ⟨2^30, 1, 0⟩ (1 / 2^34) := by
  obtain ⟨q, e, relay, h⟩ := real
  intro Ξ law nonce fresh p eligible
  exact Rat.le_trans (h.primitives.hash Ξ law nonce fresh p
    ⟨eligible.1, Nat.le_trans eligible.2 (work_lower h.environment.cost)⟩) (hash_price h)

/-- Instantiation with an explicit full-support law rules out satisfying the
transcript condition by absence of uniform sources. -/
public theorem hash_bytes_required (real : Realizable d plan en v) (p : Oracle.Player)
    (eligible : Oracle.Eligible ⟨2^30, 1, 0⟩ p) :
    (bytes 32).probability (fun nonce => TranscriptHash.Win nonce p) ≤ 1 / 2^34 :=
  hash_required real _ (bytes 32) id (bytes_uniform 32) p eligible

/-- The HMAC and AEAD games must also hold for all offered suites, even if
the deployment itself never negotiates some of those suites. -/
public theorem channel_required (real : Realizable d plan en v) :
    FinishedSecurity ⟨2^30, 1, 0⟩ (1 / 2^57) ∧
    RecordSecurity ⟨2^30, Channel.maxSeals, 0⟩ (1 / 2^57) := by
  obtain ⟨q, e, relay, h⟩ := real
  have bound := channel_price h
  have work := work_lower h.environment.cost
  obtain ⟨_, _, _, _, _, _, hf, hr⟩ := h.primitives.errors
  constructor
  · refine ⟨by decide +kernel, ?_⟩
    intro s offered Ξ law tape uniform p eligible
    exact Rat.le_trans (h.primitives.finished.2 s offered law tape uniform p
        ⟨eligible.1, Nat.le_trans eligible.2 work⟩)
        (Rat.le_trans (below_left hr) bound)
  · obtain ⟨priv, integ, x, y, z, game⟩ := h.primitives.record
    refine ⟨priv, integ, x, y, Rat.le_trans z (Rat.le_trans (below_right hf) bound), ?_⟩
    intro s offered Ξ law tape uniform p eligible
    exact game s offered law tape uniform p ⟨eligible.1, Nat.le_trans eligible.2 work⟩

end TlsAuthentication.Witness
