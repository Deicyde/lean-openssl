module

public import TlsAuthentication.Foundations.AuthoritySubset

/-!
# Dense enrollment classes indexed by a small number of public wires

After the independent advice is fixed, group all successful edge witnesses
by any chosen projection of the authority input. The number of enrollment
inputs within a group is unrestricted. A list of possible raw certificates
per group suffices, regardless of their locations in the original messages.
The compiler chooses one TLS length-prefixed representative per certificate.
-/

namespace TlsAuthentication.Foundations.Authority
open Targets Composition Experiment Spec.TlsConn
open scoped Classical

variable {Ω S : Type} {d : Deployment Ω S} {plan : ServicePlan S}
  {en : Enrollment Ω} {q : Resources} {e : Advantages}

private def words : Nat → List Circuit.Bits
  | 0 => [[]]
  | k+1 => (words k).map (false :: ·) ++ (words k).map (true :: ·)

private theorem words_length (k : Nat) : (words k).length = 2^k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [words,List.length_append,List.length_map,List.length_map,
      ih,Nat.pow_succ,Nat.mul_two]

private theorem mem_words {x : Circuit.Bits} {k : Nat} (hx : x.length = k) : x ∈ words k := by
  subst k
  induction x with
  | nil => exact List.mem_cons_self
  | cons b xs ih =>
    rw [List.length_cons,words,List.mem_append]
    cases b
    · exact Or.inl (List.mem_map.mpr ⟨xs,ih,rfl⟩)
    · exact Or.inr (List.mem_map.mpr ⟨xs,ih,rfl⟩)

public theorem batchView_count (d : Deployment Ω S) (en : Enrollment Ω)
    (indices : List Nat) (B : Ω → Prop) :
    (batchKeys d.law (batchView d en indices) B).length ≤ 2^indices.length := by
  rw [← words_length]
  apply (ReplayTable.rowKeys_nodup d.law (batchView d en indices) (fun ω _ => B ω)).length_le_of_subset
  intro k hk
  obtain ⟨ω,_,rfl,_⟩ := mem_batchKeys.mp hk
  exact mem_words (List.length_map _)

private noncomputable def packet (raw : Bytes) : Bytes :=
  if h : ∃ x : Bytes, x.length ≤ 16384 ∧ candidateAt x 0 = raw then Classical.choose h else []

private theorem packet_ok {body : Bytes} {i : Nat} (small : body.length ≤ 16384) :
    (packet (candidateAt body i)).length ≤ 16384 ∧
      candidateAt (packet (candidateAt body i)) 0 = candidateAt body i := by
  have h : ∃ x : Bytes, x.length ≤ 16384 ∧ candidateAt x 0 = candidateAt body i :=
    ⟨body.drop i, by rw [List.length_drop]; omega, by rw [candidateAt,List.drop_zero]; rfl⟩
  rw [packet,dite_eq_left h]
  exact Classical.choose_spec h

/-- A fixed list for each projected class, with only one witnessed edge
required per successful sample. There is no count of distinct bodies,
byte offsets, or enrollment inputs in this condition. -/
@[expose] public def ProjectedLists (d : Deployment Ω S) (plan : ServicePlan S)
    (en : Enrollment Ω) (q : Resources) (a : d.Attacker) (z : Advice d) (indices : List Nat) : Prop :=
  ∃ xs : Circuit.Bits → List Bytes, (∀ k, (xs k).length ≤ 16384) ∧
    ∀ ω, d.law.support ω → ∀ i body, EdgeRow d plan en q a z i ω body →
    ∃ j y, EdgeRow d plan en q a z j ω y ∧ candidateAt y j ∈ xs (batchView d en indices ω)

/-- A list of exceptions is charged by the enrollment mass bound.
All other selected samples need a candidate on the list of their class. -/
@[expose] public def PartialLists (d : Deployment Ω S) (plan : ServicePlan S)
    (en : Enrollment Ω) (q : Resources) (a : d.Attacker) (z : Advice d) (indices : List Nat)
    (n : Nat) (other : List Circuit.Bits) : Prop :=
  ∃ xs : Circuit.Bits → List Bytes, (∀ k, (xs k).length ≤ n) ∧
    ∀ ω, d.law.support ω → ∀ i body, EdgeRow d plan en q a z i ω body →
    (∃ j y, EdgeRow d plan en q a z j ω y ∧ candidateAt y j ∈ xs (batchView d en indices ω)) ∨
      authorityInput d.game en.book ω ∈ other

/-- No limit on the number of enrolled keys, even within one class.
Lists and coordinates may depend on the attacker and independent advice. -/
public theorem authorization_of_mixed_lists (env : Conditional.Environment d plan en q)
    (ca : AuthorityIntegrity d.game en.book (q.limits 0) e.authority)
    (lists : ∀ a z, ∃ indices : List Nat, (∀ i ∈ indices, i < q.endpoint) ∧
      Lookup.projectBudget q.endpoint indices.length 16384 (2^indices.length) + 54 ≤ q.work ∧
      ∃ (n : Nat) (other : List Circuit.Bits),
        (n : Rat) * e.authority + (other.length : Rat) * keyMassLimit ≤ e.issuance ∧
        PartialLists d plan en q a z indices n other)
    (v : VerifiedImplementation d.address) (r : Recorder) (hr : Recording d r) :
    d.game.AuthorizationBound r (budget d v plan q e) := by
  refine authorization_of_partial_subsets env ca ?_ v r hr
  intro a z
  obtain ⟨indices,bounded,price,n,other,cost,xs,short,hit⟩ := lists a z
  let which := fun (j : Nat) (k : Circuit.Bits) => ((xs k)[j]?).getD []
  let B := fun (j : Nat) (ω : Ω) => ∃ i body, EdgeRow d plan en q a z i ω body ∧
    candidateAt body i = which j (batchView d en indices ω)
  refine ⟨n,B,other,?_,cost,?_⟩
  · intro j _
    refine Funded.projected indices q.endpoint 16384 (fun k => packet (which j k)) bounded
      (Nat.le_trans (Nat.add_le_add_right (Lookup.projectBudget_mono (Nat.le_refl _)
        (batchView_count d en indices (B j))) _) price) ?_
    rintro ω _ ⟨i,body,edge,eq⟩
    have small : body.length ≤ 16384 := by
      obtain ⟨_,_,_,done,_,_,_,_,_,cap,rfl⟩ := edge.1
      exact Recorder.captured_cap (Recorder.actual_advances _ _) done cap
    have good := packet_ok (i := i) small
    rw [← eq, good.2]
    exact ⟨good.1,edge.2.2⟩
  · intro ω hw i body yes
    rcases hit ω hw i body yes with ⟨k,y,edge,mem⟩ | tail
    · left
      obtain ⟨j,hj,eq⟩ := List.mem_iff_getElem.mp mem
      exact ⟨j,Nat.lt_of_lt_of_le hj (short _),k,y,edge,
        by unfold which; rw [List.getElem?_eq_getElem hj, Option.getD_some,eq]⟩
    · exact Or.inr tail

public theorem authorization_of_projected (env : Conditional.Environment d plan en q)
    (ca : AuthorityIntegrity d.game en.book (q.limits 0) e.authority)
    (lists : ∀ a z, ∃ indices : List Nat, (∀ i ∈ indices, i < q.endpoint) ∧
      Lookup.projectBudget q.endpoint indices.length 16384 (2^indices.length) + 54 ≤ q.work ∧
      ProjectedLists d plan en q a z indices)
    (v : VerifiedImplementation d.address) (r : Recorder) (hr : Recording d r) :
    d.game.AuthorizationBound r (budget d v plan q e) := by
  refine authorization_of_mixed_lists env ca ?_ v r hr
  intro a z
  obtain ⟨indices,bounded,price,xs,short,hit⟩ := lists a z
  refine ⟨indices,bounded,price,16384,[],?_,xs,short,fun ω hw i x h => Or.inl (hit ω hw i x h)⟩
  rw [List.length_nil,show ((0 : Nat) : Rat) = 0 from rfl,Rat.zero_mul,Rat.add_zero]
  exact Rat.le_refl

/-- This numerical check concerns the upper estimate of the compiler. -/
public theorem projected_threshold :
    Lookup.projectBudget Calibration.resources.endpoint 29 16384 (2^29) + 54 ≤
      Calibration.resources.work ∧
    Calibration.resources.work < Lookup.projectBudget Calibration.resources.endpoint 30 16384 (2^30) + 54 := by
  decide +kernel

public theorem calibrated_projected (env : Conditional.Environment d plan en Calibration.resources)
    (ca : AuthorityIntegrity d.game en.book (Calibration.resources.limits 0) e.authority)
    (lists : ∀ a z, ∃ indices : List Nat, (∀ i ∈ indices, i < Calibration.resources.endpoint) ∧
      indices.length ≤ 29 ∧ ProjectedLists d plan en Calibration.resources a z indices)
    (v : VerifiedImplementation d.address) (r : Recorder) (hr : Recording d r) :
    d.game.AuthorizationBound r (budget d v plan Calibration.resources e) := by
  refine authorization_of_projected env ca ?_ v r hr
  intro a z
  obtain ⟨indices,bounded,short,works⟩ := lists a z
  exact ⟨indices,bounded,Nat.le_trans (Nat.add_le_add_right
    (Lookup.projectBudget_mono short (Nat.pow_le_pow_right (by decide) short)) _)
    projected_threshold.1,works⟩

/-- In units of the calibrated key-mass ceiling, a projected list slot
costs 2^64 units. Unused slots can instead pay directly for remaining
enrollment inputs. The full 2^78 budget is unchanged. -/
public theorem calibrated_mixed (env : Conditional.Environment d plan en Calibration.resources)
    (ca : AuthorityIntegrity d.game en.book (Calibration.resources.limits 0) Calibration.errors.authority)
    (lists : ∀ a z, ∃ indices : List Nat, (∀ i ∈ indices, i < Calibration.resources.endpoint) ∧
      indices.length ≤ 29 ∧ ∃ (n : Nat) (other : List Circuit.Bits),
        n * 2^64 + other.length ≤ 2^78 ∧
        PartialLists d plan en Calibration.resources a z indices n other)
    (v : VerifiedImplementation d.address) (r : Recorder) (hr : Recording d r) :
    d.game.AuthorizationBound r (budget d v plan Calibration.resources Calibration.errors) := by
  refine authorization_of_mixed_lists env ca ?_ v r hr
  intro a z
  obtain ⟨indices,bounded,short,n,other,limit,works⟩ := lists a z
  refine ⟨indices,bounded,Nat.le_trans (Nat.add_le_add_right
    (Lookup.projectBudget_mono short (Nat.pow_le_pow_right (by decide) short)) _)
    projected_threshold.1,n,other,?_,works⟩
  have sub := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr limit)
    (show 0 ≤ keyMassLimit by decide +kernel)
  rw [Rat.natCast_add,Rat.natCast_mul,Rat.add_mul,Rat.mul_assoc,
    show ((2^64 : Nat) : Rat) * keyMassLimit = Calibration.errors.authority by decide +kernel,
    show ((2^78 : Nat) : Rat) * keyMassLimit = Calibration.errors.issuance by decide +kernel] at sub
  exact sub

end TlsAuthentication.Foundations.Authority
