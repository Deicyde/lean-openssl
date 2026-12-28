module

public import TlsAuthentication.Foundations.Lookup

/-!
# Translating circuit operands to a selected list of input wires

After n NAND gates, addresses below n+2 still refer to the computed bits
and the two constants. Other addresses refer to the selected input wires.
Requests beyond the selection go to the false constant, matching the
circuit's read of a missing bit. No new gates are introduced.
-/

namespace TlsAuthentication.Foundations.Authority.Lookup
open Targets Circuit Spec.TlsConn

@[expose] public def route (indices : List Nat) (n i : Nat) : Nat :=
  if i < n+2 then i else
    n + match indices[i - (n+2)]? with
        | some j => j + 2
        | none => 0

@[expose] public def rewire (indices : List Nat) : Nat → Code → Code
  | _, [] => []
  | n, g :: gs => (route indices n g.1, route indices n g.2) :: rewire indices (n+1) gs

private theorem shift (indices : List Nat) (n i : Nat) :
    route indices (n+1) (i+1) = route indices n i + 1 := by
  unfold route
  rw [show i+1 - (n+1+2) = i - (n+2) by omega]
  by_cases h : i < n+2
  · rw [ite_eq_left (by omega), ite_eq_left h]
  · rw [ite_eq_right (by omega), ite_eq_right h, Nat.add_right_comm]

private theorem route_start (indices : List Nat) (x : Bits) (i : Nat) :
    wire (false :: true :: x) (route indices 0 i) =
      wire (false :: true :: indices.map (wire x)) i := by
  match i with
  | 0 => rfl
  | 1 => rfl
  | j+2 =>
    rw [route, ite_eq_right (by omega), Nat.add_sub_cancel, Nat.zero_add]
    change wire (false :: true :: x) _ = wire (indices.map (wire x)) j
    unfold wire
    rw [List.getElem?_map]
    cases indices[j]? <;> rfl

private theorem run_cons (xs : Bits) (g : Nat × Nat) (gs : Code) :
    run xs (g :: gs) = run ((!(wire xs g.1 && wire xs g.2)) :: xs) gs := rfl

private theorem rewire_run (indices : List Nat) (n : Nat) (xs ys : Bits) (code : Code)
    (h : ∀ i, wire xs (route indices n i) = wire ys i) (i : Nat) :
    wire (run xs (rewire indices n code)) (route indices (n + code.length) i) =
      wire (run ys code) i := by
  induction code generalizing n xs ys with
  | nil => exact h i
  | cons g gs ih =>
    rw [rewire, List.length_cons, show n + (gs.length + 1) = n + 1 + gs.length by omega,
      run_cons, run_cons]
    simp only [h]
    apply ih
    intro j
    cases j with
    | zero => rfl
    | succ j =>
      rw [shift]
      exact h j

/-- All computed results and both constants agree with evaluation on the
projected input. Only the gate operands change. -/
public theorem rewire_wire (indices : List Nat) (code : Code) (x : Bits)
    (i : Nat) (hi : i < code.length + 2) :
    wire (gates x (rewire indices 0 code)) i =
      wire (gates (indices.map (wire x)) code) i := by
  have h := rewire_run indices 0 _ _ code (route_start indices x) i
  rw [Nat.zero_add, route, ite_eq_left hi] at h
  exact h

public theorem rewire_length (indices : List Nat) (n : Nat) (code : Code) :
    (rewire indices n code).length = code.length := by
  induction code generalizing n with
  | nil => rfl
  | cons g gs ih => rw [rewire, List.length_cons, ih, List.length_cons]

private theorem route_bound {width : Nat} {indices : List Nat}
    (bounded : ∀ j ∈ indices, j < width) (n i : Nat) :
    route indices n i ≤ n + width + 2 := by
  unfold route
  split
  · omega
  · split
    · rename_i j hj
      have := bounded j (List.mem_of_getElem? hj)
      change n + (j+2) ≤ n + width + 2
      omega
    · omega

public theorem rewire_uses {width : Nat} {indices : List Nat}
    (bounded : ∀ j ∈ indices, j < width) (n : Nat) (code : Code) :
    Uses (rewire indices n code) (n + code.length + width + 2) := by
  induction code generalizing n with
  | nil => intro p h; cases h
  | cons g gs ih =>
    rw [rewire, List.length_cons, show n + (gs.length + 1) = n+1+gs.length by omega]
    intro p hp
    rcases List.mem_cons.mp hp with rfl | h
    · constructor
      · exact Nat.le_trans (route_bound bounded n g.1) (by omega)
      · exact Nat.le_trans (route_bound bounded n g.2) (by omega)
    · exact ih (n+1) p h

end TlsAuthentication.Foundations.Authority.Lookup
