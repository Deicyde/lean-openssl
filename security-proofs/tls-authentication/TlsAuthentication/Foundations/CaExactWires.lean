module

public import TlsAuthentication.Foundations.AuthoritySubset
import all TlsAuthentication.Foundations.Extract
import all TlsAuthentication.Foundations.LookupProject

/-!
# Running a network round on a projected copy of the CA input

Addresses 0 and 1 supply constants. Each other address is selected before
the experiment. Rewiring includes packet references to the input as well
as gate operands. The network round need not be a lookup table.
-/

namespace TlsAuthentication.Foundations.Authority.Exact
open Targets Circuit Lookup Extract

/-- The tape requested by a round can contain arbitrary fixed data mixed
with public bits. Absent input bits have the standard zero convention. -/
@[expose] public def tape (pins : List Nat) (input : Bits) : Bits :=
  pins.map (wire (false :: true :: input))

@[expose] public def atGate (pins : List Nat) (done i : Nat) : Nat :=
  if i < done + 2 then i else done + pins[i - (done + 2)]?.getD 0

@[expose] public def relocate (pins : List Nat) : Nat → Code → Code
  | _, [] => []
  | n, g :: gs => (atGate pins n g.1, atGate pins n g.2) :: relocate pins (n+1) gs

@[expose] public def replay (pins : List Nat) (r : Round) : Replay :=
  ⟨relocate pins 0 r.code,r.packet.map (Vector.map (atGate pins r.code.length))⟩

private theorem shift (pins : List Nat) (n i : Nat) :
    atGate pins (n+1) (i+1) = atGate pins n i + 1 := by
  unfold atGate
  rw [show i+1 - (n+1+2) = i - (n+2) by omega]
  split <;> split <;> omega

private theorem start (pins : List Nat) (x : Bits) (i : Nat) :
    wire (false :: true :: x) (atGate pins 0 i) = wire (false :: true :: tape pins x) i := by
  match i with
  | 0 => rfl
  | 1 => rfl
  | j+2 =>
    rw [atGate, ite_eq_right (by omega), Nat.add_sub_cancel, Nat.zero_add]
    change wire (false :: true :: x) _ = wire (tape pins x) j
    unfold wire tape
    rw [List.getElem?_map]
    cases pins[j]? <;> rfl

private theorem step (xs : Bits) (g : Nat × Nat) (gs : Code) :
    run xs (g :: gs) = run ((!(wire xs g.1 && wire xs g.2)) :: xs) gs := rfl

private theorem run_eq (pins : List Nat) (n : Nat) (xs ys : Bits) (code : Code)
    (h : ∀ i, wire xs (atGate pins n i) = wire ys i) (i : Nat) :
    wire (run xs (relocate pins n code)) (atGate pins (n + code.length) i) =
      wire (run ys code) i := by
  induction code generalizing n xs ys with
  | nil => exact h i
  | cons g gs ih =>
    rw [relocate, List.length_cons, show n + (gs.length + 1) = n + 1 + gs.length by omega,
      step, step]
    simp only [h]
    apply ih
    intro j
    cases j with
    | zero => rfl
    | succ j =>
      rw [shift]
      exact h j

private theorem read_eq (xs ys : Bits) (f : Nat → Nat)
    (agree : ∀ i, wire xs (f i) = wire ys i) (indices : List Nat) :
    readNat xs (indices.map f) = readNat ys indices := by
  induction indices with
  | nil => rfl
  | cons i is ih =>
    simp only [readNat,List.map_cons,List.foldr_cons,agree] at ih ⊢
    rw [ih]

/-- Exactly the network packet including unused padding. -/
public theorem replay_bytes (pins : List Nat) (r : Round) (x : Bits) :
    (replay pins r).bytes x = (Replay.mk r.code r.packet).bytes (tape pins x) := by
  unfold replay Replay.bytes
  simp only [List.map_map]
  apply List.map_congr_left
  intro v _
  unfold Function.comp Replay.byte
  rw [Vector.toList_map]
  apply congrArg UInt8.ofNat
  apply read_eq
  intro i
  have agree := run_eq pins 0 _ _ r.code (start pins x) i
  rw [Nat.zero_add] at agree
  exact agree

/-- The variable-length payload used in the actual round is a prefix. -/
public theorem payload_prefix (pins : List Nat) (r : Round) (x : Bits) :
    Oracle.payload (gates (tape pins x) r.code) r <+: (replay pins r).bytes x := by
  rw [replay_bytes]
  unfold Oracle.payload Replay.bytes
  rw [List.map_take]
  exact List.take_prefix _ _

end TlsAuthentication.Foundations.Authority.Exact
