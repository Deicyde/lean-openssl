module

public import TlsAuthentication.Foundations.CaPacketMux

/-!
# Variable shifts of an arbitrary register window

Use the high bits first. A layer reads its selector from the original
registers below all earlier layers. Only the valid prefix is specified,
so a TLS decoder may ignore the remaining padding.
-/

namespace TlsAuthentication.Foundations.Authority.Packet
open Targets Circuit Lookup

/-- The cap ensures out-of-window inputs never incur a large wire fee. -/
@[expose] public def layout (w : Nat) (src : Nat → Nat) (bits : List Nat) (i : Nat) :=
  match bits with
  | [] => src i
  | _ :: _ => 4 * min i w

@[expose] public def barrel (w : Nat) (src : Nat → Nat) (dist : Nat) : List Nat → Code
  | [] => []
  | s :: bits =>
    let prev := barrel w src (2*dist) bits
    let reg := layout w src bits
    prev ++ bank (prev.length+s) reg (fun i => reg (i+dist)) 0 w

public theorem barrel_length (w : Nat) (src : Nat → Nat) (dist : Nat) (bits : List Nat) :
    (barrel w src dist bits).length = 4*w*bits.length := by
  induction bits generalizing dist with
  | nil => rfl
  | cons s bits ih => rw [barrel,List.length_append,bank_length,ih,List.length_cons,Nat.mul_succ]

private theorem value (xs : Bits) (s : Nat) (bits : List Nat) (dist : Nat) :
    dist * readNat xs (s :: bits) =
      (if wire xs s then dist else 0) + 2 * dist * readNat xs bits := by
  change dist * (2*readNat xs bits + (if wire xs s then 1 else 0)) = _
  rw [Nat.mul_add,← Nat.mul_assoc,Nat.mul_comm dist 2]
  cases wire xs s <;> simp [Nat.add_comm]

public theorem barrel_read (xs : Bits) (w : Nat) (src : Nat → Nat) (dist : Nat)
    (bits : List Nat) (i : Nat) (inside : i+dist*readNat xs bits < w) :
    wire (run xs (barrel w src dist bits)) (layout w src bits i) =
      wire xs (src (i+dist*readNat xs bits)) := by
  induction bits generalizing dist i with
  | nil =>
    change wire xs (src i) = wire xs (src (i+dist*0))
    rw [Nat.mul_zero,Nat.add_zero]
  | cons s bits ih =>
    have lt : i < w := by omega
    rw [barrel,layout,Nat.min_eq_left (Nat.le_of_lt lt),run_append,bank_read _ _ _ _ _ _ _ lt,
      wire_after,Nat.zero_add]
    rw [value] at inside ⊢
    split
    · rename_i yes
      rw [ite_eq_left yes] at inside
      rw [← Nat.add_assoc]
      exact ih _ _ (by omega)
    · rename_i no
      rw [ite_eq_right no] at inside
      rw [Nat.zero_add]
      exact ih _ _ (by omega)

public theorem layout_le {w cap : Nat} {src : Nat → Nat} (bound : ∀ j, src j ≤ cap)
    (bits : List Nat) (j : Nat) :
    layout w src bits j ≤ 4*w*bits.length + cap := by
  cases bits with
  | nil => simpa only [layout,List.length_nil,Nat.mul_zero,Nat.zero_add] using bound j
  | cons s bits =>
    rw [layout,List.length_cons,Nat.mul_succ]
    omega

public theorem barrel_uses {cap : Nat} {src : Nat → Nat} (w : Nat) (dist : Nat)
    (bound : ∀ j, src j ≤ cap) (bits : List Nat) (hs : ∀ s ∈ bits, s ≤ cap) :
    Uses (barrel w src dist bits) (4*w*bits.length+cap) := by
  induction bits generalizing dist with
  | nil => intro p h; cases h
  | cons s bits ih =>
    rw [barrel,List.length_cons,Nat.mul_succ]
    apply Uses.append ((ih _ (fun k hk => hs k (List.mem_cons_of_mem _ hk))).weaken (by omega))
    rw [barrel_length,show 4*w*bits.length + 4*w + cap = 4*w + (4*w*bits.length+cap) by omega]
    exact bank_uses (Nat.add_le_add_left (hs s List.mem_cons_self) _)
      (layout_le bound bits) (fun i => layout_le bound bits (i+dist)) _ _

end TlsAuthentication.Foundations.Authority.Packet
