module

public import TlsAuthentication.Foundations.ReplayEdge
public import TlsAuthentication.Foundations.LookupProject

/-!
# Exact handling of fixed certificate answers and zero error

The original endpoint and network floors already pay for a fixed
16 KiB body with arbitrary bytes and arbitrary offset. This controls
each *fixed* answer. For a zero primitive error, finite additivity
suffices to handle every answer, including sample-dependent answers.
For positive errors this last step would generally incur a loss.
-/

namespace TlsAuthentication.Foundations.Authority
open Targets Composition Experiment Spec.TlsConn

variable {Ω S : Type} {d : Deployment Ω S} {plan : ServicePlan S}
  {en : Enrollment Ω} {q : Resources} {e : Advantages}

private theorem le_of_same {x y : Rat} (h : x = y) : x ≤ y := by rw [h]; exact Rat.le_refl

public theorem literal_replay (env : Conditional.Environment d plan en q)
    (body : Bytes) (short : body.length ≤ 16384) :
    ∃ replay : Extract.Replay, replay.size + 54 ≤ q.work ∧
      ∀ input, body <+: replay.bytes input := by
  let table : List Lookup.Row := [([],body)]
  refine ⟨Lookup.project [] 16384 table, ?_, ?_⟩
  · have price := Lookup.project_size_le 0 [] 16384 table (by simp)
    have lower : 2^24 ≤ q.endpoint :=
      Nat.le_trans env.cost.traffic (Nat.le_trans (by omega :
        d.limits.work ≤ d.limits.work + d.limits.rounds + 1) env.cost.size.network)
    have pay := Nat.le_trans (Nat.mul_le_mul lower
      (Nat.succ_le_succ env.cost.depth)) env.cost.simulation
    refine Nat.le_trans (Nat.add_le_add_right price 54) (Nat.le_trans ?_ pay)
    change Lookup.projectBudget 0 0 16384 1 + 54 ≤ 2^24 * 65
    decide +kernel
  · intro input
    rw [Lookup.project_bytes]
    exact Lookup.correct 0 16384 table (by simpa only [table,List.mem_singleton,forall_eq] using short)
      (by simp [table]) ([],body) List.mem_cons_self

/-- Apply the game to a single body regardless of the sampled authority
input. Only bodies that actually decode a nonempty field are needed. -/
public theorem fixed_candidate (env : Conditional.Environment d plan en q)
    {ε : Rat} (ca : AuthorityIntegrity d.game en.book (q.limits 0) ε)
    (body : Bytes) (short : body.length ≤ 16384) (i : Nat) (valid : candidateAt body i ≠ []) :
    d.law.probability (fun ω => (en.book ω).Forgery (candidateAt body i)) ≤ ε := by
  obtain ⟨replay,price,works⟩ := literal_replay env body short
  refine Rat.le_trans ?_ (ca (replay.player i) (replay.eligible_of_size i price))
  apply le_of_same
  apply d.law.probability_congr
  intro ω _
  dsimp only
  rw [replay.correct_of_nonempty i _ (works _) valid]

/-- No dictionary size hypothesis is necessary when the CA primitive
rules out every eligible answer with probability one. No calibration
or implementation-domain assumption is used. -/
public theorem no_edge_mass (env : Conditional.Environment d plan en q)
    (ca : AuthorityIntegrity d.game en.book (q.limits 0) 0)
    (a : d.Attacker) (i : Nat) :
    d.law.probability (HasEdge d plan en q a i) ≤ 0 := by
  refine d.law.by_cells (fun ω => ω) (HasEdge d plan en q a i) (fun _ => False)
    (fun x _ => x ≤ 0) Rat.le_refl ?_ ?_
  · intro x _ y _ hx hy
    simpa only [Rat.add_zero] using Rat.le_trans (Rat.add_le_add_right.mpr hx)
      (Rat.add_le_add_left.mpr hy)
  · intro u
    by_cases edge : HasEdge d plan en q a i u
    · obtain ⟨body,⟨_,_,_,done,_,_,_,_,w,cap,rfl⟩,_,forged⟩ := edge
      have paid := fixed_candidate env ca _ (Recorder.captured_cap (Recorder.actual_advances _ _) done cap)
        i forged.nonempty
      refine Rat.le_trans ?_ paid
      have sub := d.law.probability_le_add
        (P := fun ω => ω = u ∧ HasEdge d plan en q a i ω)
        (Q := fun ω => (en.book ω).Forgery (candidateAt w.certificate.body.items i)) (Bad := fun _ => False)
        (fun ω _ _ h => h.1.symm ▸ forged)
      simpa only [d.law.probability_false, Rat.add_zero] using sub
    · apply le_of_same
      exact d.law.probability_of_disjoint_support _ (fun _ _ h => edge (h.1 ▸ h.2))

public theorem authorization_zero (env : Conditional.Environment d plan en q)
    (ca : AuthorityIntegrity d.game en.book (q.limits 0) e.authority)
    (zero : e.authority = 0)
    (v : VerifiedImplementation d.address) (r : Recorder) (hr : Recording d r) :
    d.game.AuthorizationBound r (budget d v plan q e) := by
  rw [zero] at ca
  refine authorization_of_edges env ?_ v r hr
  intro a i _
  rw [zero]
  exact no_edge_mass env ca a i

end TlsAuthentication.Foundations.Authority
