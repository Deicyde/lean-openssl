module

public import TlsAuthentication.Foundations.CaBinAnswer
public import TlsAuthentication.Foundations.CaBinMin

/-! # A length-ranked certificate layout

Sort the raw TLS fields by decreasing length, retaining duplicates.
The first i+1 entries all pay for at least the selected field and its
two length headers. The resulting width varies with the ordinal alone.
-/

namespace TlsAuthentication.Foundations.Authority.Machine
open Targets

@[expose] public def rankWidth (i : Nat) : Nat := 16380 / (i+1) - 5

@[expose] public def rankLookup (fields : List Bytes) (i : Nat) : Option Bytes :=
  (fields.mergeSort (fun a b => decide (b.length ≤ a.length)))[i]?

private theorem sum_perm {xs ys : List Nat} (same : xs.Perm ys) : xs.sum = ys.sum := by
  induction same with
  | nil => rfl
  | cons _ _ ih => rw [List.sum_cons,List.sum_cons,ih]
  | swap => simp only [List.sum_cons]; omega
  | trans _ _ l r => exact l.trans r

private theorem rank_cost {fields : List Bytes} {i : Nat} {raw : Bytes}
    (order : fields.Pairwise (fun a b => b.length ≤ a.length))
    (read : fields[i]? = some raw) :
    (raw.length + 5) * (i+1) ≤ 5 * fields.length + (fields.map List.length).sum := by
  induction fields generalizing i with
  | nil => simp at read
  | cons head tail ih =>
    have step := List.pairwise_cons.mp order
    rw [List.length_cons,List.map_cons,List.sum_cons]
    cases i with
    | zero =>
      cases read
      rw [Nat.mul_one]
      omega
    | succ i =>
      have hit : tail[i]? = some raw := read
      have longer := step.1 raw (List.mem_of_getElem? hit)
      have rest := ih step.2 hit
      rw [Nat.mul_succ]
      omega

public theorem rank_cover {fields : List Bytes} {raw : Bytes}
    (size : 4 + 5 * fields.length + (fields.map List.length).sum ≤ 16384)
    (count : fields.length ≤ 364) (mem : raw ∈ fields) :
    ∃ i, i < 364 ∧ rankLookup fields i = some raw ∧ raw.length ≤ rankWidth i := by
  let le := fun a b : Bytes => decide (b.length ≤ a.length)
  have same := List.mergeSort_perm fields le
  obtain ⟨i,hit⟩ := List.mem_iff_getElem?.mp (same.mem_iff.mpr mem)
  have ix := (List.getElem?_eq_some_iff.mp hit).choose
  rw [same.length_eq] at ix
  refine ⟨i,Nat.lt_of_lt_of_le ix count,hit,?_⟩
  have order : (fields.mergeSort le).Pairwise (fun a b => b.length ≤ a.length) := by
    have trans : ∀ a b c, le a b = true → le b c = true → le a c = true := by
      simp only [le,decide_eq_true_eq]
      exact fun _ _ _ ab bc => Nat.le_trans bc ab
    have total : ∀ a b, (le a b || le b a) = true := by
      simp only [le,Bool.or_eq_true,decide_eq_true_eq]
      exact fun _ _ => Nat.le_total _ _
    simpa only [le,decide_eq_true_eq] using List.pairwise_mergeSort trans total fields
  have cost := rank_cost order hit
  rw [same.length_eq,sum_perm (same.map List.length)] at cost
  have room : raw.length + 5 ≤ 16380 / (i+1) :=
    (Nat.le_div_iff_mul_le (Nat.succ_pos i)).mpr (Nat.le_trans cost (by omega))
  unfold rankWidth
  omega

variable {Ω S : Type} {d : Deployment Ω S} {plan : ServicePlan S} {en : Enrollment Ω}
  {q : Resources}

@[expose] public def ranked (env : Conditional.Environment d plan en q)
    (a : d.Attacker) (z : Advice d) : Layout d plan q a z where
  slots := 364
  width := rankWidth
  lookup := rankLookup
  short := by
    intro i
    have := Nat.div_le_self 16380 (i+1)
    unfold rankWidth
    omega
  cover := by
    intro u body key hu src raw mem
    exact rank_cover (Cut.source_size env hu src).1 (Cut.source_count env hu src) mem

end TlsAuthentication.Foundations.Authority.Machine
