module

public import TlsAuthentication.Foundations.SignSourceSelect
import all TlsAuthentication.Foundations.SignWireTrial

/-!
# Project only the inputs actually used to select a disclosure

Compute dependencies backwards through a NAND program. Unused gates and
payloads can depend on unavailable replies. A client round does not need
even the address inputs. All wire comparisons use the same zero extension
as Circuit.run.
-/

namespace TlsAuthentication.Foundations.Signatures.Order.Source
open Targets Circuit Authority

@[expose] public def parents (gate : Nat × Nat) : Nat → List Nat
  | 0 => [gate.1,gate.2]
  | i+1 => [i]

@[expose] public def cone : List (Nat × Nat) → List Nat → List Nat
  | [], sinks => sinks
  | gate :: tail, sinks => (cone tail sinks).flatMap (parents gate)

@[expose] public def Inputs (r : Round) (sinks : List Nat) (a b : Bits) :=
  ∀ i, i+2 ∈ cone r.code sinks → wire a i = wire b i

private theorem agree (code : List (Nat × Nat)) (sinks : List Nat) (a b : Bits)
    (inAgree : ∀ i ∈ cone code sinks, wire a i = wire b i) :
    ∀ i ∈ sinks, wire (Lookup.run a code) i = wire (Lookup.run b code) i := by
  induction code generalizing a b with
  | nil => exact inAgree
  | cons gate tail ih =>
    rw [cone] at inAgree
    apply ih ((!(wire a gate.1 && wire a gate.2)) :: a)
      ((!(wire b gate.1 && wire b gate.2)) :: b)
    intro j hit
    have through (i) (mem : i ∈ parents gate j) :=
      inAgree i (List.mem_flatMap.mpr ⟨j,hit,mem⟩)
    cases j with
    | zero =>
      have h1 := through gate.1 (by simp [parents])
      have h2 := through gate.2 (by simp [parents])
      change (!(wire a gate.1 && wire a gate.2)) = (!(wire b gate.1 && wire b gate.2))
      rw [h1,h2]
    | succ j => exact through j (by simp [parents])

public theorem Inputs.outputs {r : Round} {sinks : List Nat} {a b : Bits}
    (h : Inputs r sinks a b) :
    ∀ i ∈ sinks, wire (gates a r.code) i = wire (gates b r.code) i := by
  apply agree r.code sinks (false :: true :: a) (false :: true :: b)
  intro i mem
  match i with
  | 0 | 1 => rfl
  | j+2 => exact h j mem

public theorem Inputs.value {r : Round} {sinks : List Nat} {a b : Bits}
    (h : Inputs r sinks a b) :
    readNat (gates a r.code) sinks = readNat (gates b r.code) sinks := by
  have ok := h.outputs
  clear h
  induction sinks with
  | nil => rfl
  | cons i is ih =>
    have next := ih (fun j m => ok j (List.mem_cons_of_mem i m))
    simp only [readNat,List.foldr_cons] at next ⊢
    rw [next,ok i List.mem_cons_self]

@[expose] public def Projects (r : Round) (pins : List Nat) (bits past : Bits) : Prop :=
  Inputs r r.tag.toList (Exact.tape pins bits) past ∧
  (control r past = 6 → Inputs r r.argument (Exact.tape pins bits) past)

public theorem identity_projection (r : Round) {bits : Bits} {n : Nat}
    (room : bits.length ≤ n) : Projects r (Exact.historyPins n []) bits bits := by
  have all := Registers.empty_agrees room
  exact ⟨fun i _ => all i,fun _ i _ => all i⟩

public theorem projected {r : Round} {pins : List Nat} {bits past : Bits} {q : Resources}
    (room : bits.length ≤ q.endpoint*q.endpoint) (layout : Projects r pins bits past) :
    let m := Oracle.eval (op q r pins) bits
    (control r past < 7 → m.tag = if control r past = 6 then 6 else 7) ∧
    (control r past = 6 → index r past ≤ q.endpoint → m.index = index r past) := by
  obtain ⟨tag,idx,_⟩ := op_read q r pins bits room
  have t : control r (Exact.tape pins bits) = control r past := layout.1.value
  rw [t] at tag
  refine ⟨tag,?_⟩
  intro yes
  have i : index r (Exact.tape pins bits) = index r past := (layout.2 yes).value
  rw [i] at idx
  exact idx

end TlsAuthentication.Foundations.Signatures.Order.Source
