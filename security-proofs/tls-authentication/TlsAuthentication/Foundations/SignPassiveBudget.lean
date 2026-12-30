module

public import TlsAuthentication.Foundations.SignPassiveBill

/-!
# Replacing any fixed subset of adaptive queries by passive replay

All tests use source syntax and the fixed public width. The global
inequality allows expensive queries to use slack from cheaper ones. A
simpler local test proves the global inequality from Adequate alone.
Both tests include two full network-size final output circuits.
-/

namespace TlsAuthentication.Foundations.Signatures.Order.Passive.Cost
open Targets Circuit

variable {Ω S : Type} {d : Deployment Ω S} {plan : ServicePlan S}
  {en : Enrollment Ω} {q : Resources} {a : d.Attacker} {l : Limits}

@[expose] public def slot (rs : Program) (width : Nat) (use : Nat → Bool)
    (f : Online.Schedule l q) (p : Round × Nat) : Oracle.Instruction :=
  if use p.2 then instruction q width (rs.take p.2) p.1 else (f.ask p.2).query p.1

/-- Eighths of a description bit. -/
@[expose] public def units (q : Resources) (rs : Program) (width : Nat)
    (use : Nat → Bool) (p : Round × Nat) : Nat :=
  if use p.2 then 8 * charge q width (rs.take p.2) p.1 else 64*p.1.size + 3*q.endpoint

@[expose] public def bill (q : Resources) (rs : Program) (width : Nat) (use : Nat → Bool) :=
  (rs.zipIdx.map (units q rs width use)).sum + 208*q.endpoint

@[expose] public def player (rs : Program) (width : Nat) (use : Nat → Bool)
    (f : Online.Schedule l q) : Oracle.Player :=
  ⟨rs.zipIdx.map (slot rs width use f),⟨f.left.result,f.right.result⟩⟩

public theorem length (rs : Program) (width : Nat) (use : Nat → Bool) (f : Online.Schedule l q) :
    (player rs width use f).queries.length = rs.length := by simp [player]

public theorem read_player (rs : Program) (width : Nat) (use : Nat → Bool)
    (f : Online.Schedule l q) {i : Nat} {r : Round} (hit : rs[i]? = some r) :
    (player rs width use f).queries[i]? = some (slot rs width use f (r,i)) := by
  obtain ⟨hi,rfl⟩ := List.getElem?_eq_some_iff.mp hit
  rw [List.getElem?_eq_getElem (by rw [length]; exact hi)]
  simp only [player,List.getElem_map,List.getElem_zipIdx,Nat.zero_add]

private theorem sum_slots (rs : Program) (width : Nat) (use : Nat → Bool)
    (f : Online.Schedule l q) (low : 2^24 ≤ q.endpoint)
    (ps : List (Round × Nat)) (room : ∀ p ∈ ps, p.1.size ≤ q.endpoint) :
    8*(((ps.map (slot rs width use f)).map Oracle.Instruction.size).sum) ≤
      (ps.map (units q rs width use)).sum := by
  induction ps with
  | nil => exact Nat.le_refl _
  | cons p ps ih =>
    have head : 8*(slot rs width use f p).size ≤ units q rs width use p := by
      unfold slot units
      split
      · exact Nat.mul_le_mul_left _ (paid _ _ _ _)
      · exact (f.ask _).charge low (room p List.mem_cons_self)
    rw [List.map_cons,List.map_cons,List.map_cons,List.sum_cons,List.sum_cons,Nat.mul_add]
    exact Nat.add_le_add head (ih (fun x m => room x (List.mem_cons_of_mem _ m)))

public theorem description (cost : Adequate d plan en q) (a : d.Attacker)
    (width : Nat) (use : Nat → Bool) (f : Online.Schedule d.limits q) :
    let p := player a.val width use f
    8*((p.queries.map Oracle.Instruction.size).sum + p.final.size) ≤ bill q a.val width use := by
  have room : d.limits.work ≤ q.endpoint := by have := cost.size.network; omega
  have low := Nat.le_trans cost.traffic room
  have left := f.left.charge low room
  have right := f.right.charge low room
  have via := sum_slots a.val width use f low a.val.zipIdx (by
    intro p mem
    obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp mem
    rw [List.getElem_zipIdx]
    exact Nat.le_trans (Online.round_size (List.getElem_mem _)) (Nat.le_trans a.property.2 room))
  simp only [player,Oracle.Instruction.size,bill]
  omega

public theorem eligible (cost : Adequate d plan en q) (a : d.Attacker)
    (width : Nat) (use : Nat → Bool) (f : Online.Schedule d.limits q)
    (budget : bill q a.val width use ≤ 8*q.work) :
    Oracle.Eligible (q.limits d.limits.rounds) (player a.val width use f) := by
  have desc := description cost a width use f
  exact ⟨Nat.le_trans (Nat.le_of_eq (length _ _ _ _)) a.property.1,
    Nat.le_of_mul_le_mul_left (Nat.le_trans desc budget) (by decide : 0 < 8)⟩

private theorem price_bound (rs : Program) (width : Nat) (use : Nat → Bool)
    (rest : Program) (start : Nat)
    (cheap : ∀ i r, rest[i]? = some r → use (start+i) = true →
      8*charge q width (rs.take (start+i)) r ≤ 64*r.size + 3*q.endpoint) :
    ((rest.zipIdx start).map (units q rs width use)).sum ≤
      64*size rest + 3*(rest.length*q.endpoint) := by
  induction rest generalizing start with
  | nil => simp [size]
  | cons r tail ih =>
    have head : units q rs width use (r,start) ≤ 64*r.size + 3*q.endpoint := by
      simp only [units]
      split
      · exact cheap 0 r rfl (by assumption)
      · exact Nat.le_refl _
    have more := ih (start+1) (by
      intro j u present
      rw [Nat.add_assoc,Nat.add_comm 1 j]
      exact cheap (j+1) u present)
    have fee : size (r :: tail) = r.size + size tail := rfl
    rw [List.zipIdx_cons,List.map_cons,List.sum_cons,fee,List.length_cons,Nat.succ_mul tail.length]
    omega

public theorem local_budget (cost : Adequate d plan en q) (a : d.Attacker)
    (width : Nat) (use : Nat → Bool)
    (cheap : ∀ i r, a.val[i]? = some r → use i = true →
      8*charge q width (a.val.take i) r ≤ 64*r.size+3*q.endpoint) :
    bill q a.val width use ≤ 8*q.work := by
  have fee := price_bound (q := q) a.val width use a.val 0 (by simpa using cheap)
  exact Nat.le_trans (Nat.add_le_add_right fee _) (Online.price_of_network cost a).2

end TlsAuthentication.Foundations.Signatures.Order.Passive.Cost
