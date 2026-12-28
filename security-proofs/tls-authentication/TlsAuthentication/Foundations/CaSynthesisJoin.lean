module

public import TlsAuthentication.Foundations.LookupProject
import all TlsAuthentication.Foundations.Lookup
import all TlsAuthentication.Foundations.LookupProject
import all TlsAuthentication.Foundations.Extract

/-!
# Combining independently synthesized outputs in the same charged circuit

NAND results are prepended to the register file. Relocate only references
that point behind the results already computed by the second fragment.
The first fragment's output wires shift by the full second code length.
-/

namespace TlsAuthentication.Foundations.Authority.Columns
open Targets Circuit Lookup Extract

@[expose] public def move (offset made i : Nat) := if i < made then i else offset + i

@[expose] public def shift (offset : Nat) : Nat → Code → Code
  | _, [] => []
  | made, p :: ps =>
    (move offset made p.1, move offset made p.2) :: shift offset (made+1) ps

private theorem shifted (offset made : Nat) (code : Code) :
    (shift offset made code).length = code.length := by
  induction code generalizing made with
  | nil => rfl
  | cons g gs ih => rw [shift,List.length_cons,ih,List.length_cons]

private theorem move_bound (a m i : Nat) : move a m i ≤ a + i := by
  unfold move; split <;> omega

private theorem shifted_uses {code : Code} {n : Nat} (h : Uses code n) (a m : Nat) :
    Uses (shift a m code) (a+n) := by
  induction code generalizing m with
  | nil => intro _ hp; cases hp
  | cons g gs ih =>
    intro p hp
    rw [shift] at hp
    rcases List.mem_cons.mp hp with rfl | tail
    · have e := h g List.mem_cons_self
      exact ⟨Nat.le_trans (move_bound _ _ _) (Nat.add_le_add_left e.1 _),
        Nat.le_trans (move_bound _ _ _) (Nat.add_le_add_left e.2 _)⟩
    · exact ih (fun x hx => h x (List.mem_cons_of_mem _ hx)) _ p tail

private theorem step (a m i : Nat) : move a (m+1) (i+1) = move a m i + 1 := by
  simp [move]; split <;> omega

private theorem run_cons (b : Bits) (p : Nat × Nat) (c : Code) :
    Lookup.run b (p :: c) = Lookup.run ((!(wire b p.1 && wire b p.2)) :: b) c := rfl

private theorem shifted_run (a m : Nat) (code : Code) (x y : Bits)
    (eq : ∀ i, wire x (move a m i) = wire y i) (i : Nat) :
    wire (Lookup.run x (shift a m code)) (move a (m+code.length) i) =
    wire (Lookup.run y code) i := by
  induction code generalizing m x y with
  | nil => exact eq i
  | cons p ps ih =>
    rw [shift,run_cons,run_cons,List.length_cons,show m+(ps.length+1)=m+1+ps.length by omega]
    simp only [eq]
    apply ih
    intro j
    cases j with
    | zero => rfl
    | succ j => rw [step]; exact eq j

@[expose] public def join (l r : Replay) : Replay :=
  ⟨l.code ++ shift l.code.length 0 r.code,
    l.packet.map (Vector.map (r.code.length + ·)) ++
    r.packet.map (Vector.map (move l.code.length r.code.length))⟩

private theorem byte_move (x y : Bits) (f : Nat → Nat) (h : ∀ i, wire x (f i) = wire y i)
    (v : Vector Nat 8) : Replay.byte x (v.map f) = Replay.byte y v := by
  have aux (is : List Nat) : readNat x (is.map f) = readNat y is := by
    induction is with
    | nil => rfl
    | cons j js ih =>
      simp only [readNat,List.foldr_cons,List.map_cons,h] at ih ⊢
      rw [ih]
  simp only [Replay.byte,Vector.toList_map,aux]

public theorem join_bytes (l r : Replay) (b : Bits) :
    (join l r).bytes b = l.bytes b ++ r.bytes b := by
  let x := false :: true :: b
  let gs := shift l.code.length 0 r.code
  have first (i : Nat) : wire (gates b (join l r).code) (r.code.length+i) =
      wire (gates b l.code) i := by
    change wire (Lookup.run x (l.code ++ gs)) _ = _
    rw [run_append,← shifted l.code.length 0 r.code]
    exact wire_after _ _ _
  have last (i : Nat) :
      wire (gates b (join l r).code) (move l.code.length r.code.length i) =
        wire (gates b r.code) i := by
    change wire (Lookup.run x (l.code ++ gs)) _ = _
    rw [run_append]
    have h := shifted_run l.code.length 0 r.code (Lookup.run x l.code) x
      (fun j => by rw [move,ite_eq_right (Nat.not_lt_zero _),wire_after]) i
    rw [Nat.zero_add] at h
    exact h
  unfold Replay.bytes
  rw [show (join l r).packet =
      l.packet.map (Vector.map (r.code.length + ·)) ++
      r.packet.map (Vector.map (move l.code.length r.code.length)) from rfl,
    List.map_append,List.map_map,List.map_map]
  congr 1
  · exact List.map_congr_left fun v _ => byte_move _ _ _ first v
  · exact List.map_congr_left fun v _ => byte_move _ _ _ last v

end TlsAuthentication.Foundations.Authority.Columns
