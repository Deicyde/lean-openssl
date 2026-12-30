module

public import TlsAuthentication.Foundations.SignPassivePaid
public import TlsAuthentication.Foundations.CaPacketMux

/-!
# Shared NAND registers over a family of inputs

A line is one fixed address of the current register list. It must return
the desired bit for every input in the family. A subsequent layer may
reuse it as often as needed, with only a shift of its address. Each
extension records both the NAND count and a bound on the operands.
-/

namespace TlsAuthentication.Foundations.Signatures.Order.Linear
open Targets Circuit Authority Authority.Lookup

public structure Board (A : Type) where
  data : A → Bits
  top : Nat

variable {A : Type} {b c d : Board A} {n m : Nat} {x y z : A → Bool}

@[expose] public def Board.line (b : Board A) (f : A → Bool) : Prop :=
  ∃ i, i ≤ b.top ∧ ∀ u, wire (b.data u) i = f u

@[expose] public def Board.reads (b : Board A) (xs : A → Bits) : Prop :=
  ∀ i, b.line (fun u => wire (xs u) i)

@[expose] public def Board.constants (b : Board A) := ∀ v : Bool, b.line (fun _ => v)

@[expose] public def Board.eval (b : Board A) (code : Code) : Board A :=
  ⟨fun u => Lookup.run (b.data u) code,b.top+code.length⟩

@[expose] public def Extends (b c : Board A) (n : Nat) : Prop :=
  ∃ code : Code, c = b.eval code ∧ code.length ≤ n ∧ Lookup.Uses code (b.top+code.length)

public theorem same (b : Board A) (n : Nat) : Extends b b n :=
  ⟨[],rfl,Nat.zero_le _,by intro p mem; contradiction⟩

public theorem Extends.weaken (h : Extends b c n) (le : n ≤ m) : Extends b c m := by
  obtain ⟨code,eq,len,use⟩ := h
  exact ⟨code,eq,Nat.le_trans len le,use⟩

public theorem Extends.then_do (one : Extends b c n) (two : Extends c d m) :
    Extends b d (n+m) := by
  obtain ⟨xs,rfl,len,bound⟩ := one
  obtain ⟨ys,rfl,len',bound'⟩ := two
  refine ⟨xs ++ ys,?_,by rw [List.length_append]; omega,?_⟩
  · simp only [Board.eval,List.length_append,Nat.add_assoc,run_append]
  rw [List.length_append,← Nat.add_assoc]
  exact Uses.append (bound.weaken (by omega)) bound'

public theorem Extends.keep (h : Extends b c n) (line : b.line x) : c.line x := by
  obtain ⟨code,rfl,_,_⟩ := h
  obtain ⟨i,hi,eq⟩ := line
  exact ⟨code.length+i,by simp only [Board.eval]; omega,
    fun u => (wire_after _ code i).trans (eq u)⟩

public theorem Extends.bits (h : Extends b c n) {xs : A → Bits} (reads : b.reads xs) :
    c.reads xs := fun i => h.keep (reads i)

public theorem Extends.consts (h : Extends b c n) (base : b.constants) :
    c.constants := fun v => h.keep (base v)

public theorem nand (left : b.line x) (right : b.line y) :
    ∃ c, Extends b c 1 ∧ c.line (fun u => !(x u && y u)) := by
  obtain ⟨i,hi,fi⟩ := left
  obtain ⟨j,hj,fj⟩ := right
  refine ⟨b.eval [(i,j)],⟨_,rfl,Nat.le_refl _,?_⟩,0,Nat.zero_le _,?_⟩
  · intro p mem
    rw [List.mem_singleton.mp mem]
    exact ⟨Nat.le_trans hi (Nat.le_add_right _ _),Nat.le_trans hj (Nat.le_add_right _ _)⟩
  intro u
  change (!(wire (b.data u) i && wire (b.data u) j)) = _
  rw [fi,fj]

public theorem Board.line.congr (h : b.line x) (eq : ∀ u, x u = y u) : b.line y :=
  funext eq ▸ h

public theorem choose (tag : b.line x) (left : b.line y) (right : b.line z) :
    ∃ c, Extends b c 4 ∧ c.line (fun u => if x u then y u else z u) := by
  obtain ⟨s,h1,nx⟩ := nand tag tag
  obtain ⟨t,h2,l⟩ := nand (h1.keep tag) (h1.keep left)
  obtain ⟨v,h3,r⟩ := nand (h2.keep nx) ((h1.then_do h2).keep right)
  obtain ⟨out,h4,ok⟩ := nand (h3.keep l) r
  refine ⟨out,((h1.then_do h2).then_do h3).then_do h4,?_⟩
  apply ok.congr
  intro u
  cases x u <;> simp

/-- One physical NAND for each original gate, independent of fan-out. -/
public theorem graph (xs : A → Bits) (available : b.reads xs) (code : Code) :
    ∃ c, Extends b c code.length ∧ c.reads (fun u => Lookup.run (xs u) code) := by
  induction code generalizing xs b with
  | nil => exact ⟨b,same _ _,available⟩
  | cons g rest ih =>
    obtain ⟨s,first,bit⟩ := nand (available g.1) (available g.2)
    let next := fun u => (!(wire (xs u) g.1 && wire (xs u) g.2)) :: xs u
    have wires : s.reads next := by
      intro i
      cases i with
      | zero => exact bit
      | succ j => exact first.keep (available j)
    obtain ⟨c,more,final⟩ := ih next wires
    exact ⟨c,(first.then_do more).weaken (by rw [List.length_cons]; omega),final⟩

public theorem evaluate (base : b.constants) {past : A → Bits}
    (available : b.reads past) (r : Round) :
    ∃ c, Extends b c r.code.length ∧ c.reads (fun u => gates (past u) r.code) := by
  apply graph (fun u => false :: true :: past u)
  intro i
  match i with
  | 0 => exact base false
  | 1 => exact base true
  | j+2 => exact available j

end TlsAuthentication.Foundations.Signatures.Order.Linear
