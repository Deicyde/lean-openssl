module

public import TlsAuthentication.Foundations.CaSynthesisCost
public import TlsAuthentication.Foundations.AuthoritySubsetLists
import all TlsAuthentication.Foundations.AuthoritySubsetLists
import all TlsAuthentication.Foundations.AuthoritySubset

/-! # Independent lookup circuits for the bytes of a single output -/

namespace TlsAuthentication.Foundations.Authority.Columns
open Targets Circuit Lookup Extract

private theorem width_of_mem {k : Nat} {x : Bits} (hx : x ∈ words k) : x.length = k := by
  induction k generalizing x with
  | zero =>
    have : x = [] := List.mem_singleton.mp hx
    rw [this]; rfl
  | succ k ih =>
    rw [words,List.mem_append] at hx
    rcases hx with h | h <;> obtain ⟨x,hx,rfl⟩ := List.mem_map.mp h <;>
      rw [List.length_cons,ih hx]

@[expose] public def byteGates (k : Nat) : Nat := gateCount k 1 (2^k)

private theorem byte_mono {a b : Nat} (ab : a ≤ b) : byteGates a ≤ byteGates b := by
  have pow := Nat.pow_le_pow_right (by decide : 0 < 2) ab
  unfold byteGates gateCount stride
  exact Nat.add_le_add (Nat.mul_le_mul (by omega) pow) (Nat.mul_le_mul_right _ (by omega))

public theorem Bounds.weaken {a b w n : Nat} {r : Replay} (h : Bounds r w n a) (ab : a ≤ b) :
    Bounds r w n b :=
  ⟨Nat.le_trans h.gates ab,h.bytes,h.uses.weaken (by omega),
    fun v hv i hi => Nat.le_trans (h.outputs v hv i hi) (by omega)⟩

public theorem one {w k : Nat} (indices : List Nat) (bounded : ∀ i ∈ indices, i < w)
    (narrow : indices.length ≤ k) (f : Bits → UInt8) :
    ∃ r, Bounds r w 1 (byteGates k) ∧ ∀ input : Bits,
      r.bytes input = [f (indices.map (wire input))] := by
  let table : List Row := (words indices.length).map fun key => (key,[f key])
  refine ⟨project indices 1 table, ?_, ?_⟩
  · apply (project_bounds indices table bounded 1).weaken
    rw [show table.length = 2^indices.length by rw [List.length_map,words_length]]
    exact byte_mono narrow
  intro input
  let key := indices.map (wire input)
  have covered := Lookup.correct indices.length 1 table (by
      intro p hp
      obtain ⟨x,_,rfl⟩ := List.mem_map.mp hp
      exact Nat.le_refl _) (by
      intro p hp q hq neq
      obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hp
      obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hq
      apply Classical.byContradiction
      intro bad
      have same := view_eq (width_of_mem hx) (width_of_mem hy)
        (fun i hi => Classical.byContradiction (fun ne => bad ⟨i,hi,ne⟩))
      subst y
      exact neq rfl)
    (key,[f key]) (List.mem_map.mpr ⟨key,mem_words (List.length_map _),rfl⟩)
  rw [project_bytes]
  exact (covered.eq_of_length (by simp [Lookup.compile,Replay.bytes])).symm

public theorem combine {n w limit : Nat} (f : Nat → Bits → UInt8)
    (each : ∀ j, j < n → ∃ r, Bounds r w 1 limit ∧ ∀ b, r.bytes b = [f j b]) :
    ∃ r, Bounds r w n (n*limit) ∧ ∀ b, r.bytes b = (List.range n).map (fun j => f j b) := by
  induction n with
  | zero =>
    exact ⟨⟨[],[]⟩,⟨Nat.zero_le _,rfl,by simp [Uses],by simp⟩,fun _ => rfl⟩
  | succ n ih =>
    obtain ⟨l,h,hl⟩ := ih (fun j hj => each j (by omega))
    obtain ⟨r,k,hr⟩ := each n (Nat.lt_succ_self _)
    refine ⟨join l r,by rw [Nat.succ_mul]; exact h.joined k,?_⟩
    intro b
    rw [join_bytes,hl,hr,List.range_succ,List.map_append]
    rfl

end TlsAuthentication.Foundations.Authority.Columns
