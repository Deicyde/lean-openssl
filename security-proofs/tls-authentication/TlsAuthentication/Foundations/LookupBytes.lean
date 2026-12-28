module

public import TlsAuthentication.Foundations.LookupBits

/-!
# Converting the output bits of the lookup into an oracle packet

The packet has a fixed capacity. A row's actual output occupies an
initial segment, with each byte using the oracle's little-endian wiring.
-/

namespace TlsAuthentication.Foundations.Authority.Lookup
open Targets Circuit Spec.TlsConn

/-- Read back an integer whose low-order bits are at the given addresses. -/
private theorem read_exact (xs : Bits) (indices : List Nat) (n : Nat)
    (fit : n < 2 ^ indices.length)
    (atBit : ∀ i (hi : i < indices.length), wire xs indices[i] = n.testBit i) :
    readNat xs indices = n := by
  induction indices generalizing n with
  | nil =>
    change n < 1 at fit
    change 0 = n
    omega
  | cons j js ih =>
    rw [List.length_cons, Nat.pow_succ] at fit
    have tail := ih (n/2) (by omega) (by
      intro i hi
      rw [Nat.testBit_div_two]
      exact atBit (i+1) (Nat.succ_lt_succ hi))
    have head : wire xs j = n.testBit 0 := atBit 0 (Nat.zero_lt_succ _)
    change 2 * readNat xs js + (if wire xs j then 1 else 0) = n
    rw [tail, head, Nat.testBit_zero]
    simp only [decide_eq_true_eq]
    split <;> omega

@[expose] public def addresses (factor j : Nat) : Vector Nat 8 :=
  (Vector.range 8).map fun k => factor * (8*j+k)

/-- Compile only the public list and its widths. The evaluation input is
supplied later through the unmodified oracle circuit interface. -/
@[expose] public def compile (width out : Nat) (table : List Row) : Extract.Replay :=
  ⟨network width table 0 (8*out), (List.range out).map (addresses (stride table.length))⟩

public theorem correct (width out : Nat) (table : List Row)
    (fits : ∀ p ∈ table, p.2.length ≤ out)
    (separated : ∀ p ∈ table, ∀ q ∈ table, p.2 ≠ q.2 →
      ∃ i, i < width ∧ wire p.1 i ≠ wire q.1 i)
    (p : Row) (hp : p ∈ table) :
    p.2 <+: (compile width out table).bytes p.1 := by
  apply List.prefix_iff_getElem?.mpr
  intro j hj
  have within := Nat.lt_of_lt_of_le hj (fits p hp)
  simp only [compile, Extract.Replay.bytes, List.getElem?_map, List.getElem?_range within,
    Option.map_some, Option.some.injEq, Extract.Replay.byte]
  apply Eq.trans _ (UInt8.ofNat_toNat (x := p.2[j]))
  apply congrArg UInt8.ofNat
  apply read_exact
  · rw [Vector.length_toList]
    exact UInt8.toNat_lt _
  · intro i hi
    rw [Vector.length_toList] at hi
    simp only [addresses, Vector.getElem_toList, Vector.getElem_map, Vector.getElem_range]
    rw [bit_at width (8*out) table separated p hp (8*j+i) (by omega), outputBit,
      show (8*j+i)/8 = j by omega, show (8*j+i)%8 = i by omega, List.getElem?_eq_getElem hj]
    rfl

end TlsAuthentication.Foundations.Authority.Lookup
