module

public import TlsAuthentication.Foundations.SignPassivePrefix

/-! # Compiling symbolic API results to the game's NAND registers -/

namespace TlsAuthentication.Foundations.Signatures.Order.Passive
open Targets Circuit Authority Authority.Lookup

public inductive Signal where
  | source (i : Nat)
  | nand (a b : Signal)

namespace Signal

@[expose] public def eval (input : Bits) : Signal → Bool
  | .source i => wire (false :: true :: input) i
  | .nand a b => !(eval input a && eval input b)

@[expose] public def bit (b : Bool) : Signal := .source (if b then 1 else 0)

public theorem eval_bit (input : Bits) (b : Bool) : eval input (bit b) = b := by
  cases b <;> rfl

@[expose] public def choose (q t e : Signal) : Signal :=
  .nand (.nand q t) (.nand (.nand q q) e)

public theorem eval_choose (input : Bits) (q t e : Signal) :
    eval input (choose q t e) = if eval input q then eval input t else eval input e := by
  simp only [choose,eval]
  cases eval input q <;> simp

@[expose] public def emit (n : Nat) : Signal → Code
  | .source i => [(n+i,n+i),(0,0)]
  | .nand a b =>
    let first := emit n a
    let second := emit (n+first.length) b
    first ++ second ++ [(second.length,0)]

public theorem emit_ok (e : Signal) (input : Bits) (n : Nat) (xs : Bits)
    (aligned : ∀ i, wire xs (n+i) = wire (false :: true :: input) i) :
    wire (Lookup.run xs (emit n e)) 0 = eval input e := by
  induction e generalizing n xs with
  | source i =>
    change (!((!(wire xs (n+i) && wire xs (n+i))) && (!(wire xs (n+i) && wire xs (n+i))))) = _
    rw [aligned]
    simp [eval]
  | nand a b ihA ihB =>
    let first := emit n a
    let second := emit (n+first.length) b
    have firstOk := ihA n xs aligned
    have secondOk := ihB (n+first.length) (Lookup.run xs first) (fun i => by
      rw [Nat.add_comm n first.length,Nat.add_assoc,wire_after,aligned])
    have retained : wire (Lookup.run (Lookup.run xs first) second) second.length = eval input a :=
      (wire_after (Lookup.run xs first) second 0).trans firstOk
    change wire (Lookup.run xs (first ++ second ++ [(second.length,0)])) 0 = _
    rw [run_append,run_append]
    change (!(wire (Lookup.run (Lookup.run xs first) second) second.length &&
      wire (Lookup.run (Lookup.run xs first) second) 0)) = _
    rw [retained,secondOk]
    rfl

@[expose] public def get (xs : List Signal) (i : Nat) := xs[i]?.getD (bit false)

public theorem eval_get (xs : List Signal) (input : Bits) (i : Nat) :
    eval input (get xs i) = wire (xs.map (eval input)) i := by
  rw [get,wire,List.getElem?_map]
  cases xs[i]? <;> rfl

@[expose] public def build (xs : List Signal) : Code → List Signal
  | [] => xs
  | g :: gs => build (.nand (get xs g.1) (get xs g.2) :: xs) gs

public theorem build_ok (input : Bits) (xs : List Signal) (code : Code) :
    (build xs code).map (eval input) = Lookup.run (xs.map (eval input)) code := by
  induction code generalizing xs with
  | nil => rfl
  | cons g gs ih =>
    rw [build,ih,List.map_cons,eval,eval_get,eval_get]
    rfl

@[expose] public def regs (past : List Signal) (r : Round) :=
  build (bit false :: bit true :: past) r.code

public theorem regs_ok (input : Bits) (past : List Signal) (r : Round) :
    (regs past r).map (eval input) = gates (past.map (eval input)) r.code := by
  rw [regs,build_ok,List.map_cons,List.map_cons,eval_bit,eval_bit]
  rfl

/-- Branch on a finite little-endian field, without inspecting any other
bits of the network packet or any row of the probability distribution. -/
@[expose] public def branch (xs : List Signal) : List Nat → (Nat → Signal) → Signal
  | [], k => k 0
  | i :: is, k => branch xs is (fun n => choose (get xs i) (k (2*n+1)) (k (2*n)))

public theorem branch_ok (input : Bits) (xs : List Signal) (is : List Nat) (k : Nat → Signal) :
    eval input (branch xs is k) = eval input (k (readNat (xs.map (eval input)) is)) := by
  induction is generalizing k with
  | nil => rfl
  | cons i is ih =>
    rw [branch,ih,eval_choose,eval_get]
    change _ = eval input (k (2*readNat (xs.map (eval input)) is +
      if wire (xs.map (eval input)) i then 1 else 0))
    split <;> rfl

end Signal
end TlsAuthentication.Foundations.Signatures.Order.Passive
