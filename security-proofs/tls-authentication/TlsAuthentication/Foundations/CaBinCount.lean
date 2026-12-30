module

public import TlsAuthentication.Targets.Game

/-!
# Count the possible certificate positions by DER length

For each nonempty entry, the first five bytes of cost account for
the certificate and extension length fields. The four fixed bytes
are paid once. Within a dyadic length class every entry costs at least
five plus the class lower bound. Filter in the original wire order.
-/

namespace TlsAuthentication.Foundations.Authority.Cut
open Targets

@[expose] public def bin (n : Nat) := n.log2
@[expose] public def binLower (k : Nat) := 2^k
@[expose] public def binUpper (k : Nat) := 2^(k+1)-1
@[expose] public def binCount (k : Nat) := 16380 / (5 + binLower k)

@[expose] public def binFields (fields : List Bytes) (k : Nat) :=
  fields.filter fun bs => bin bs.length == k

@[expose] public def binSlots := ((List.range 14).map binCount).sum

public theorem bin_slots : binSlots = 9851 := by decide +kernel

public theorem bin_slots_lt : binSlots < 16384 := by rw [bin_slots]; decide

variable {fields : List Bytes} {bs : Bytes} {k j : Nat}

public theorem bin_bounds (positive : 0 < bs.length) (eq : bin bs.length = k) :
    binLower k ≤ bs.length ∧ bs.length ≤ binUpper k := by
  subst k
  exact ⟨Nat.log2_self_le (Nat.ne_of_gt positive),
    Nat.le_sub_one_of_lt Nat.lt_log2_self⟩

public theorem mem_bin :
    bs ∈ binFields fields k ↔ bs ∈ fields ∧ bin bs.length = k := by
  simp [binFields]

private theorem charge (pos : ∀ raw ∈ fields, 0 < raw.length) (k : Nat) :
    (binFields fields k).length * (5 + binLower k) ≤
      5 * fields.length + (fields.map List.length).sum := by
  induction fields with
  | nil => simp [binFields]
  | cons first rest ih =>
    have budget := ih (fun raw h => pos raw (List.mem_cons_of_mem _ h))
    have head := pos first List.mem_cons_self
    unfold binFields at budget ⊢
    rw [List.filter_cons,List.length_cons,List.map_cons,List.sum_cons]
    split
    · rename_i test
      have low := (bin_bounds head (eq_of_beq test)).1
      rw [List.length_cons,Nat.succ_mul]
      omega
    · omega

public theorem bin_count (size : 4 + 5 * fields.length + (fields.map List.length).sum ≤ 16384)
    (pos : ∀ raw ∈ fields, 0 < raw.length) (k : Nat) :
    (binFields fields k).length ≤ binCount k := by
  have paid := charge pos k
  exact (Nat.le_div_iff_mul_le (by omega : 0 < 5 + binLower k)).mpr (by omega)

private theorem bytes_le (mem : bs ∈ fields) :
    bs.length ≤ (fields.map List.length).sum := by
  induction fields with
  | nil => contradiction
  | cons first rest ih =>
    rw [List.map_cons,List.sum_cons]
    rcases List.mem_cons.mp mem with rfl | tail
    · exact Nat.le_add_right _ _
    · exact Nat.le_trans (ih tail) (Nat.le_add_left _ _)

public theorem bin_member (size : 4 + 5 * fields.length + (fields.map List.length).sum ≤ 16384)
    (pos : ∀ raw ∈ fields, 0 < raw.length) (mem : bs ∈ fields) :
    ∃ k j, k < 14 ∧ j < binCount k ∧ (binFields fields k)[j]? = some bs ∧
      binLower k ≤ bs.length ∧ bs.length ≤ binUpper k := by
  let k := bin bs.length
  have bounded : k < 14 := (Nat.log2_lt (Nat.ne_of_gt (pos _ mem))).mpr (by
    have := bytes_le mem
    omega)
  have hit : bs ∈ binFields fields k := mem_bin.mpr ⟨mem,rfl⟩
  obtain ⟨j,lookup⟩ := List.mem_iff_getElem?.mp hit
  have small := (List.getElem?_eq_some_iff.mp lookup).choose
  exact ⟨k,j,bounded,Nat.lt_of_lt_of_le small (bin_count size pos k),lookup,bin_bounds (pos _ mem) rfl⟩

/-- The fixed list of every admissible (length class, position) pair.
No execution-dependent field is used to prepare this list. -/
@[expose] public def binPositions : List (Nat × Nat) :=
  (List.range 14).flatMap fun i => (List.range (binCount i)).map (fun n => (i,n))

public theorem bin_positions : binPositions.length = binSlots := by
  simp [binPositions,List.length_flatMap,binSlots]

public theorem bin_position : (k,j) ∈ binPositions ↔ k < 14 ∧ j < binCount k := by
  simp only [binPositions,List.mem_flatMap,List.mem_map,List.mem_range,Prod.mk.injEq]
  constructor
  · rintro ⟨i,hi,n,hn,rfl,rfl⟩
    exact ⟨hi,hn⟩
  rintro ⟨hk,hj⟩
  exact ⟨k,hk,j,hj,rfl,rfl⟩

@[expose] public def binIndex (k j : Nat) := binPositions.idxOf (k,j)

@[expose] public def binAt (i : Nat) : Nat × Nat := binPositions[i]?.getD (0,0)

public theorem bin_index_lt (hk : k < 14) (hj : j < binCount k) : binIndex k j < binSlots := by
  rw [← bin_positions,binIndex]
  exact List.idxOf_lt_length_iff.mpr (bin_position.mpr ⟨hk,hj⟩)

public theorem bin_at (hk : k < 14) (hj : j < binCount k) : binAt (binIndex k j) = (k,j) := by
  have lt := List.idxOf_lt_length_iff.mpr (bin_position.mpr ⟨hk,hj⟩)
  rw [binAt,binIndex,List.getElem?_eq_getElem lt,List.getElem_idxOf lt]
  rfl

public theorem bin_valid (i : Nat) :
    (binAt i).1 < 14 ∧ (binAt i).2 < binCount (binAt i).1 := by
  rw [← bin_position]
  unfold binAt
  cases look : binPositions[i]? with
  | some pair => exact List.mem_of_getElem? look
  | none => exact bin_position.mpr (by decide +kernel)

/-- A fixed slot selects a bounded-size field or fails. -/
@[expose] public def binLocator (fields : List Bytes) (i : Nat) : Option Bytes :=
  (binFields fields (binAt i).1)[(binAt i).2]?

public theorem bin_locator (size : 4 + 5 * fields.length + (fields.map List.length).sum ≤ 16384)
    (pos : ∀ raw ∈ fields, 0 < raw.length) (mem : bs ∈ fields) :
    ∃ i, i < binSlots ∧ binLocator fields i = some bs ∧
      binLower (binAt i).1 ≤ bs.length ∧ bs.length ≤ binUpper (binAt i).1 := by
  obtain ⟨k,j,hk,hj,read,bound⟩ := bin_member size pos mem
  refine ⟨binIndex k j,bin_index_lt hk hj,?_⟩
  rw [binLocator,bin_at hk hj]
  exact ⟨read,bound⟩

end TlsAuthentication.Foundations.Authority.Cut
