module

public import TlsAuthentication.Foundations.SignPacketRead
import all tls.Wire

/-!
# Scheme decoding in eight NAND gates

The upper octet's bit 3 distinguishes the two ECDSA encodings. For
these, upper bit 0 selects the tag. For the four other encodings the
low two bits select tags 2 through 5. Each output bit takes at most
two adaptive reads of these four positions.
-/

namespace TlsAuthentication.Foundations.Signatures.Order.SignPacket
open Targets Circuit Authority.Lookup Online Spec.Tlsext

variable {Ω S : Type} {d : Deployment Ω S} {plan : ServicePlan S}
  {en : Enrollment Ω} {q : Resources} {a : d.Attacker} {z : Advice d}

@[expose] public def decodeBit (j : Nat) (upper0 upper3 lower0 lower1 : Bool) : Bool :=
  if upper3 then
    if j = 0 then lower0 else if j = 1 then !lower1 else lower1
  else if j = 0 then upper0 else false

private def formula (j : Nat) (a b c d : Bool) :=
  if j = 0 then a || (b && c) else if j = 1 then b && !d else b && d

private theorem truth : ∀ t : Fin 8, ∀ j : Fin 3,
    let alg := (scheme t.val).getD 0
    (scheme t.val).isSome = true →
    decodeBit j.val ((hi alg.toNat).toNat.testBit 0) ((hi alg.toNat).toNat.testBit 3)
      ((lo alg.toNat).toNat.testBit 0) ((lo alg.toNat).toNat.testBit 1) =
    t.val.testBit j.val ∧
    formula j.val ((hi alg.toNat).toNat.testBit 0) ((hi alg.toNat).toNat.testBit 3)
      ((lo alg.toNat).toNat.testBit 0) ((lo alg.toNat).toNat.testBit 1) =
    t.val.testBit j.val := by decide +kernel

public theorem tag_bit (env : Conditional.Environment d plan en q)
    (v : Supported d plan q a z) (j : Fin 3) :
    decodeBit j.val (flag v 4 0) (flag v 4 3) (flag v 5 0) (flag v 5 1) =
      (needed a.val.length v).tag.testBit j.val := by
  obtain ⟨alg,eq,h,l,_⟩ := fields env v
  have k := truth ⟨_,(terminal_size env v).1⟩ j
  simp only [eq,Option.isSome_some,Option.getD_some,forall_const] at k
  simp only [flag,h,l,k.1]

/-- Inputs are arbitrary register addresses. Existing registers shift
by exactly eight as the new gates prepend their results. -/
@[expose] public def decode (u v x y : Nat) : Code :=
  [(u,u),(v+1,x+1),(1,0),(y+3,y+3),(v+4,0),(0,0),(v+6,y+6),(0,0)]

@[expose] public def result (j : Nat) := if j = 0 then 5 else if j = 1 then 2 else 0

private theorem hw (input : Bits) (u v x y : Nat) (j : Fin 3) :
    wire (run input (decode u v x y)) (result j.val) =
      formula j.val (wire input u) (wire input v) (wire input x) (wire input y) := by
  by_cases zero : j.val = 0
  · rw [result,ite_eq_left zero]
    change (!((!(wire input u && wire input u)) && (!(wire input v && wire input x)))) = _
    simp only [formula,zero,↓reduceIte]
    cases wire input u <;> cases wire input v <;> cases wire input x <;> rfl
  by_cases one : j.val = 1
  · rw [result,ite_eq_right zero,ite_eq_left one]
    let b := !(wire input v && (!(wire input y && wire input y)))
    change (!(b && b)) = _
    simp only [formula,one,↓reduceIte]
    unfold b
    cases wire input v <;> cases wire input y <;> rfl
  rw [result,ite_eq_right zero,ite_eq_right one]
  let b := !(wire input v && wire input y)
  change (!(b && b)) = _
  simp only [formula,zero,one,↓reduceIte]
  unfold b
  cases wire input v <;> cases wire input y <;> rfl

public theorem scheme_gates (env : Conditional.Environment d plan en q)
    (src : Supported d plan q a z → Bits) (u v x y : Nat)
    (inputs : ∀ w, wire (src w) u = flag w 4 0 ∧ wire (src w) v = flag w 4 3 ∧
      wire (src w) x = flag w 5 0 ∧ wire (src w) y = flag w 5 1) :
    Available (fun w => run (src w) (decode u v x y)) 3 (fun w => (needed a.val.length w).tag) := by
  intro j
  refine ⟨result j.val,?_⟩
  intro w
  obtain ⟨a,b,c,d⟩ := inputs w
  rw [hw,a,b,c,d]
  obtain ⟨alg,eq,h,l,_⟩ := fields env w
  have k := truth ⟨_,(terminal_size env w).1⟩ j
  simp only [eq,Option.isSome_some,Option.getD_some,forall_const] at k
  simp only [flag,h,l,k.2]

/-- With projected pins the four gate operands are adjacent to the
constants. Both the address and vector-length prefixes are charged. -/
@[expose] public def schemeRound : Round := { blank with code := decode 2 3 4 5 }

public theorem scheme_price : schemeRound.size ≤ 160 := by decide +kernel

public theorem scheme_lines (env : Conditional.Environment d plan en q)
    (input : Supported d plan q a z → Bits) (tail : List Nat) (u v x y : Nat)
    (inputs : ∀ w, let xs := false :: true :: input w
      wire xs u = flag w 4 0 ∧ wire xs v = flag w 4 3 ∧
      wire xs x = flag w 5 0 ∧ wire xs y = flag w 5 1) :
    Available (lines schemeRound (u::v::x::y::tail) input) 3
      (fun w => (needed a.val.length w).tag) :=
  scheme_gates env (fun w => false :: true :: Authority.Exact.tape (u::v::x::y::tail) (input w))
    2 3 4 5 inputs

end TlsAuthentication.Foundations.Signatures.Order.SignPacket
