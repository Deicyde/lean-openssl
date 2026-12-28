module

public import TlsAuthentication.Foundations.LookupRows

/-!
# Lookup outputs and their wire addresses

Generate the outputs from the last bit to the first. Each selector occupies
a block of the same length, so a fixed multiple of the bit number is its
address in the final tape. The source bits follow the oracle's byte order.
-/

namespace TlsAuthentication.Foundations.Authority.Lookup
open Targets Circuit Spec.TlsConn

@[expose] public def outputBit (i : Nat) (bs : Bytes) : Bool :=
  (bs[i / 8]?.getD 0).toNat.testBit (i % 8)

@[expose] public def outputs (w : Nat) (ps : List Row) : Nat → Nat → Code
  | _, 0 => []
  | pos, n+1 => outputs w ps (pos+1) n ++
      selectBit w (stride ps.length * n + stride w * ps.length)
        (outputBit pos) (stride ps.length * n) ps

public theorem outputs_length (w : Nat) (ps : List Row) (pos n : Nat) :
    (outputs w ps pos n).length = stride ps.length * n := by
  induction n generalizing pos with
  | zero => rfl
  | succ n ih =>
    rw [outputs, List.length_append, ih, select_length, Nat.mul_succ]

public theorem outputs_uses (w : Nat) (ps : List Row) (pos n : Nat) :
    Uses (outputs w ps pos n) (stride ps.length * n + stride w * ps.length) := by
  induction n generalizing pos with
  | zero => intro p h; cases h
  | succ n ih =>
    rw [outputs, Nat.mul_succ]
    exact ((ih (pos+1)).weaken (by omega)).append
      ((select_uses _ _ _ _ _ (Nat.le_refl _)).weaken (by omega))

@[expose] public def network (w : Nat) (ps : List Row) (pos n : Nat) : Code :=
  markers w ps ++ outputs w ps pos n

public theorem network_length (w : Nat) (ps : List Row) (pos n : Nat) :
    (network w ps pos n).length = stride w * ps.length + stride ps.length * n := by
  rw [network, List.length_append, markers_length, outputs_length]

public theorem network_uses (w : Nat) (ps : List Row) (pos n : Nat) :
    Uses (network w ps pos n) (stride w * ps.length + stride ps.length * n + w + 2) :=
  ((markers_uses w ps).weaken (by omega)).append ((outputs_uses w ps pos n).weaken (by omega))

private theorem head_output (w : Nat) (ps : List Row) (input : Bits) (pos n : Nat) :
    wire (gates input (network w ps pos (n+1))) 0 = true ↔
      ∃ p ∈ ps, Agrees w input p.1 ∧ outputBit pos p.2 = true := by
  change wire (run (false :: true :: input) (network w ps pos (n+1))) 0 = true ↔ _
  rw [network, outputs, ← List.append_assoc, run_append]
  apply select_correct
  · have move := wire_after (false :: true :: input) (network w ps (pos+1) n) 1
    rw [network_length, Nat.add_comm (stride w * ps.length)] at move
    exact move
  · have moved := (markers_correct w input ps).shift (outputs w ps (pos+1) n)
    rw [outputs_length, Nat.add_zero] at moved
    rw [run_append]
    exact moved

public theorem network_correct (w : Nat) (ps : List Row) (input : Bits) (pos n j : Nat)
    (hj : j < n) :
    wire (gates input (network w ps pos n)) (stride ps.length * j) = true ↔
      ∃ p ∈ ps, Agrees w input p.1 ∧ outputBit (pos+j) p.2 = true := by
  induction n generalizing pos j with
  | zero => omega
  | succ n ih =>
    cases j with
    | zero =>
      rw [Nat.mul_zero, Nat.add_zero]
      exact head_output w ps input pos n
    | succ j =>
      have moved := wire_after (gates input (network w ps (pos+1) n))
        (selectBit w (stride ps.length * n + stride w * ps.length)
          (outputBit pos) (stride ps.length * n) ps) (stride ps.length * j)
      rw [select_length] at moved
      change wire (run (false :: true :: input) (network w ps pos (n+1)))
        (stride ps.length * (j+1)) = true ↔ _
      rw [network, outputs, ← List.append_assoc, run_append, Nat.mul_succ,
        Nat.add_comm (stride ps.length * j), show pos + (j+1) = pos+1+j by omega]
      exact Iff.trans (iff_of_eq (congrArg (· = true) moved)) (ih (pos+1) j (by omega))

/-- A row's own marker is set. Every other set marker has identical output. -/
public theorem bit_at (width n : Nat) (table : List Row)
    (separated : ∀ p ∈ table, ∀ q ∈ table, p.2 ≠ q.2 →
      ∃ i, i < width ∧ wire p.1 i ≠ wire q.1 i)
    (p : Row) (hp : p ∈ table) (j : Nat) (hj : j < n) :
    wire (gates p.1 (network width table 0 n)) (stride table.length * j) =
      outputBit j p.2 := by
  rw [Bool.eq_iff_iff, network_correct width table p.1 0 n j hj, Nat.zero_add]
  constructor
  · rintro ⟨q, hq, eq, h⟩
    by_cases same : p.2 = q.2
    · rwa [same]
    obtain ⟨i, lt, ne⟩ := separated p hp q hq same
    exact (ne (eq i lt)).elim
  · exact fun h => ⟨p, hp, fun _ _ => rfl, h⟩

end TlsAuthentication.Foundations.Authority.Lookup
