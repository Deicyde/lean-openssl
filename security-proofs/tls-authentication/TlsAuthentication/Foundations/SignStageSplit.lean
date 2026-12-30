module

public import TlsAuthentication.Foundations.SignBitsLogic

/-!
# Composing decision trees with fixed probes

A preliminary list of wire reads partitions the samples into cells.
Each cell can use its own decision tree. The extra depth equals the
length of the list, regardless of how many cells are inhabited.
-/

namespace TlsAuthentication.Foundations.Signatures.Order.Observed
open Targets Circuit
open BitsTest (Reads)

variable {A : Type} {input : A → Bits} {want : A → Bool} {check : A → Prop} {depth : Nat}

public theorem reads_restrict {smaller : A → Prop} (h : Reads input want depth check)
    (sub : ∀ u, smaller u → check u) : Reads input want depth smaller := by
  induction depth generalizing check smaller with
  | zero => exact fun u v hu hv => h u v (sub u hu) (sub v hv)
  | succ depth ih =>
    obtain ⟨j,branches⟩ := h
    exact ⟨j,fun b => ih (branches b) (fun u hu => ⟨sub u hu.1,hu.2⟩)⟩

public theorem reads_weaken {more : Nat} (h : Reads input want depth check)
    (le : depth ≤ more) : Reads input want more check := by
  induction le with
  | refl => exact h
  | step _ ih => exact ⟨0,fun _ => reads_restrict ih (fun _ hu => hu.1)⟩

public theorem constant_bit (b : Bool) (same : ∀ u, check u → want u = b) :
    Reads input want depth check :=
  reads_weaken (depth := 0) (fun u v hu hv => (same u hu).trans (same v hv).symm) (Nat.zero_le _)

public theorem read_bit (j : Nat) (pos : 0 < depth)
    (same : ∀ u, check u → wire (input u) j = want u) :
    Reads input want depth check := by
  apply reads_weaken (depth := 1) _ pos
  exact ⟨j,fun _ u v hu hv =>
    (same u hu.1).symm.trans (hu.2.trans (hv.2.symm.trans (same v hv.1)))⟩

public theorem merge_reads (pins : List Nat)
    (h : ∀ bs : Bits, Reads input want depth
      (fun u => check u ∧ pins.map (wire (input u)) = bs)) :
    Reads input want (depth + pins.length) check := by
  induction pins generalizing check with
  | nil => exact reads_restrict (h []) (fun _ hu => ⟨hu,rfl⟩)
  | cons j pins ih =>
    rw [List.length_cons,← Nat.add_assoc]
    refine ⟨j,fun b => ih (check := fun u => check u ∧ wire (input u) j = b) ?_⟩
    intro bs
    apply reads_restrict (h (b :: bs))
    rintro u ⟨⟨hu,first⟩,rest⟩
    exact ⟨hu,by rw [List.map_cons,first,rest]⟩

private theorem read_pins (bits : Bits) (pins : List Nat) :
    readNat bits pins =
      (pins.map (wire bits)).foldr (fun b n => 2*n + if b then 1 else 0) 0 := by
  induction pins with
  | nil => rfl
  | cons j pins ih =>
    simp only [readNat,List.map_cons,List.foldr_cons] at ih ⊢
    rw [ih]

/-- The inactive side never has to interpret the tag. -/
public theorem four_reads {active : A → Bool} {tag : A → Nat}
    (yes : ∃ j, ∀ u, wire (input u) j = active u)
    (see : ∃ pins : Vector Nat 3, ∀ u, active u = true → readNat (input u) pins.toList = tag u)
    (off : Reads input want depth (fun u => check u ∧ active u = false))
    (on : ∀ t, Reads input want depth (fun u => check u ∧ active u = true ∧ tag u = t)) :
    Reads input want (depth+4) check := by
  obtain ⟨j,hj⟩ := yes
  obtain ⟨pins,values⟩ := see
  refine ⟨j,?_⟩
  intro b
  cases b with
  | false =>
    apply reads_weaken (depth := depth) _ (Nat.le_add_right _ _)
    exact reads_restrict off fun u hu => ⟨hu.1,(hj u).symm.trans hu.2⟩
  | true =>
    have size : pins.toList.length = 3 := Vector.length_toList
    change Reads input want (depth + 3) _
    rw [← size]
    apply merge_reads
    intro bs
    apply reads_restrict (on (bs.foldr (fun b n => 2*n + if b then 1 else 0) 0))
    rintro u ⟨⟨hu,wireEq⟩,bits⟩
    have activeEq := (hj u).symm.trans wireEq
    exact ⟨hu,activeEq,by rw [← values u activeEq,read_pins,bits]⟩

end TlsAuthentication.Foundations.Signatures.Order.Observed
