module

public import TlsAuthentication.Foundations.SignPassiveWires

/-!
# Charging symbolic NAND trees without constructing them

Each original gate has a scalar cost for duplicating the subexpression
at that wire. Every source and every possible response bit costs exactly
two gates, independent of its value. Thus one pass through the original
register list gives the exact sizes of all expressions in the round.
-/

namespace TlsAuthentication.Foundations.Signatures.Order.Passive.Cost
open Targets Circuit Authority Authority.Lookup Signal

@[expose] public def mass : Signal → Nat
  | .source _ => 2
  | .nand a b => mass a + mass b + 1

@[expose] public def within (width : Nat) : Signal → Prop
  | .source i => i ≤ width+1
  | .nand a b => within width a ∧ within width b

@[expose] public def Rated (width : Nat) (signal : Signal) (n : Nat) : Prop :=
  mass signal = n ∧ within width signal

variable {w n a b : Nat} {x y z : Signal}

public theorem leaf (w : Nat) (v : Bool) : Rated w (bit v) 2 := by
  cases v <;> exact ⟨rfl,by simp [bit,within]⟩

public theorem Rated.nand (left : Rated w x a) (right : Rated w y b) :
    Rated w (.nand x y) (a+b+1) :=
  ⟨by rw [mass,left.1,right.1],left.2,right.2⟩

@[expose] public def mux (n a b : Nat) : Nat := 3*n+a+b+4

public theorem Rated.choose (query : Rated w z n) (left : Rated w x a) (right : Rated w y b) :
    Rated w (Signal.choose z x y) (mux n a b) := by
  rw [show mux n a b = n+a+1+(n+n+1+b+1)+1 by unfold mux; omega]
  exact (query.nand left).nand ((query.nand query).nand right)

@[expose] public def atWire (costs : List Nat) (i : Nat) := costs[i]?.getD 2

@[expose] public def runCost (costs : List Nat) : Code → List Nat
  | [] => costs
  | g :: tail => runCost ((atWire costs g.1 + atWire costs g.2 + 1) :: costs) tail

@[expose] public def register (r : Round) := atWire (runCost [] r.code)

@[expose] public def Leaves (width : Nat) (xs : List Signal) : Prop :=
  ∀ e ∈ xs, Rated width e 2

public theorem start (w : Nat) : Leaves w (pub w) := by
  intro e mem
  obtain ⟨i,inRange,rfl⟩ := List.mem_map.mp mem
  have lt := List.mem_range.mp inRange
  exact ⟨rfl,by rw [within]; omega⟩

public theorem Leaves.append {xs : List Signal} (h : Leaves w xs) (bs : Bits) :
    Leaves w (xs ++ bs.map bit) := by
  intro e mem
  rcases List.mem_append.mp mem with prev | reply
  · exact h e prev
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp reply
  exact leaf _ _

private theorem build_rated (xs : List Signal) (costs : List Nat) (code : Code)
    (aligned : ∀ i, Rated w (get xs i) (atWire costs i)) :
    ∀ i, Rated w (get (build xs code) i) (atWire (runCost costs code) i) := by
  induction code generalizing xs costs with
  | nil => exact aligned
  | cons g gs ih =>
    rw [build,runCost]
    apply ih
    intro i
    cases i with
    | zero => exact (aligned _).nand (aligned _)
    | succ j => exact aligned j

public theorem register_rated {past : List Signal} (leaves : Leaves w past) (r : Round) :
    ∀ i, Rated w (get (regs past r) i) (register r i) := by
  apply build_rated (bit false :: bit true :: past) [] r.code
  intro i
  have all : Leaves w (bit false :: bit true :: past) := by
    intro e mem
    simp only [List.mem_cons] at mem
    rcases mem with rfl | rfl | h
    · exact leaf _ _
    · exact leaf _ _
    · exact leaves _ h
  unfold Signal.get
  change Rated _ _ 2
  cases eq : (bit false :: bit true :: past)[i]? with
  | none => exact leaf _ _
  | some e => exact all e (List.mem_of_getElem? eq)

end TlsAuthentication.Foundations.Signatures.Order.Passive.Cost
