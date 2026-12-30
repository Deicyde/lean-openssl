module

public import TlsAuthentication.Foundations.LookupGates

/-! # Computing a column of the actual signing policy from live wires

Each output bit can inspect a different sequence of input bits. The
second address may depend on the first bit, and so on. The specification
only relates pairs of supported samples. No common bound on the number
of samples, or a table of their outputs, enters the gate count.
-/

namespace TlsAuthentication.Foundations.Signatures.Order.BitsTest
open Targets Circuit Authority.Lookup

variable {A : Type} {input : A → Bits} {want : A → Bool} {care : A → Prop}

/-- A decision at depth zero must already be independent of the sample. -/
@[expose] public def Reads (input : A → Bits) (want : A → Bool) : Nat → (A → Prop) → Prop
  | 0, P => ∀ u v, P u → P v → want u = want v
  | k+1, P => ∃ i, ∀ b, Reads input want k (fun u => P u ∧ wire (input u) i = b)

@[expose] public def gatesFor : Nat → Nat
  | 0 => 0
  | 1 => 1
  | n+2 => 2 * gatesFor (n+1) + 4

private theorem fixed (h : Reads input want 0 care) :
    ∃ b, ∀ u, care u → b = want u := by
  by_cases yes : ∃ u, care u
  · obtain ⟨v,hv⟩ := yes
    exact ⟨want v,fun u hu => h v u hv hu⟩
  exact ⟨false,fun u h => (yes ⟨u,h⟩).elim⟩

/-- The accumulator already contains the two constants and all the live
wires, possibly after code for other output bits. -/
private def Includes (input acc : A → Bits) : Prop :=
  ∀ i, ∃ j, ∀ u, wire (acc u) j = wire (false :: true :: input u) i

private theorem Includes.more {acc : A → Bits} (h : Includes input acc) (code : Code) :
    Includes input (fun u => run (acc u) code) := by
  intro i
  obtain ⟨j,ok⟩ := h i
  exact ⟨code.length+j,fun u => (wire_after _ _ _).trans (ok u)⟩

private def mux (i x y : Nat) : Code :=
  [(i,i),(0,x+1),(i+2,y+2),(0,1)]

private theorem mux_ok (v : Bits) (i x y : Nat) :
    wire (run v (mux i x y)) 0 = if wire v i then wire v y else wire v x := by
  change (!((!(wire v i && wire v y)) && (!(!(wire v i && wire v i) && wire v x)))) = _
  cases wire v i <;> cases wire v x <;> cases wire v y <;> rfl

private theorem one {acc : A → Bits} (h : Reads input want 1 care)
    (seen : Includes input acc) :
    ∃ (code : Code) (j : Nat), code.length ≤ 1 ∧
      ∀ u, care u → wire (run (acc u) code) j = want u := by
  obtain ⟨i,branches⟩ := h
  obtain ⟨x,hx⟩ := fixed (branches false)
  obtain ⟨y,hy⟩ := fixed (branches true)
  obtain ⟨j,eq⟩ := seen (i+2)
  change ∀ u, wire (acc u) j = wire (input u) i at eq
  by_cases same : x = y
  · obtain ⟨k,read⟩ := seen (if x then 1 else 0)
    refine ⟨[],k,by decide,fun u hu => ?_⟩
    rw [show run (acc u) [] = acc u from rfl,read]
    have out : wire (false :: true :: input u) (if x then 1 else 0) = x := by cases x <;> rfl
    rw [out]
    cases e : wire (input u) i
    · exact hx u ⟨hu,e⟩
    · exact same.trans (hy u ⟨hu,e⟩)
  cases x <;> cases y <;> first | contradiction | skip
  · refine ⟨[],j,by decide,fun u hu => ?_⟩
    change wire (acc u) j = _
    rw [eq]
    cases e : wire (input u) i
    · exact hx u ⟨hu,e⟩
    · exact hy u ⟨hu,e⟩
  · refine ⟨[(j,j)],0,Nat.le_refl _,fun u hu => ?_⟩
    change (!(wire (acc u) j && wire (acc u) j)) = _
    rw [eq]
    cases e : wire (input u) i
    · exact hx u ⟨hu,e⟩
    · exact hy u ⟨hu,e⟩

private theorem make {acc : A → Bits} {n : Nat} (h : Reads input want n care)
    (seen : Includes input acc) :
    ∃ (code : Code) (j : Nat), code.length ≤ gatesFor n ∧
      ∀ u, care u → wire (run (acc u) code) j = want u := by
  induction n generalizing acc care with
  | zero =>
    obtain ⟨b,ok⟩ := fixed h
    obtain ⟨i,eq⟩ := seen (if b then 1 else 0)
    refine ⟨[],i,Nat.le_refl _,fun u hu => (eq u).trans ?_⟩
    rw [← ok u hu]
    cases b <;> rfl
  | succ n ih =>
    cases n with
    | zero => exact one h seen
    | succ n =>
      obtain ⟨i,both⟩ := h
      obtain ⟨a,x,len,readX⟩ := ih (both false) seen
      obtain ⟨b,y,len',readY⟩ := ih (both true) (seen.more a)
      obtain ⟨j,eq⟩ := ((seen.more a).more b) (i+2)
      refine ⟨a ++ b ++ mux j (b.length+x) y,0,?_,fun u hu => ?_⟩
      · rw [List.length_append,List.length_append,gatesFor]
        change _ + 4 ≤ _
        omega
      rw [run_append,run_append,mux_ok,eq u,wire_after]
      change (if wire (input u) i then _ else _) = _
      cases e : wire (input u) i
      · exact readX u ⟨hu,e⟩
      · exact readY u ⟨hu,e⟩

@[expose] public def Contains (source : A → Bits) (xs : List (A → Bool)) :=
  ∀ f ∈ xs, ∃ j, ∀ u, wire (source u) j = f u

private theorem all {n : Nat} {acc : A → Bits} (seen : Includes input acc)
    (xs : List (A → Bool)) (easy : ∀ f ∈ xs, Reads input f n (fun _ => True)) :
    ∃ code : Code, code.length ≤ gatesFor n * xs.length ∧
      Contains (fun u => run (acc u) code) xs := by
  induction xs generalizing acc with
  | nil => exact ⟨[],Nat.zero_le _,fun _ h => by contradiction⟩
  | cons f fs ih =>
    obtain ⟨a,j,la,hj⟩ := make (easy f List.mem_cons_self) seen
    obtain ⟨b,lb,hb⟩ := ih (seen.more a) (fun _ h => easy _ (List.mem_cons_of_mem _ h))
    refine ⟨a ++ b,?_,?_⟩
    · rw [List.length_append,List.length_cons,Nat.mul_succ]; omega
    simp only [run_append]
    intro g hg
    rcases List.mem_cons.mp hg with rfl | h
    · exact ⟨b.length + j,fun u => (wire_after _ _ _).trans (hj u trivial)⟩
    exact hb g h

public theorem realize {n : Nat} (xs : List (A → Bool))
    (easy : ∀ f ∈ xs, Reads input f n (fun _ => True)) :
    ∃ code : Code, code.length ≤ gatesFor n * xs.length ∧
      Contains (fun u => gates (input u) code) xs :=
  all (acc := fun u => false :: true :: input u) (fun i => ⟨i,fun _ => rfl⟩) xs easy

end TlsAuthentication.Foundations.Signatures.Order.BitsTest
