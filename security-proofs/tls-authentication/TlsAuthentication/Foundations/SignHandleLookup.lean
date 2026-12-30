module

public import TlsAuthentication.Foundations.SignHandleTerminal
public import TlsAuthentication.Foundations.Lookup

/-!
# A NAND selector for a directory index

Each observed label contributes a single equality test shared by all
output bits. Auxiliary pins follow the label and remain available for
the scheme and digest. One low bit per byte is used in the lookup.
-/

namespace TlsAuthentication.Foundations.Signatures.Order.Source.Selector
open Targets Circuit Authority Authority.Lookup Online

variable {A : Type} {Ω S : Type} {d : Deployment Ω S} {plan : ServicePlan S}
  {q : Resources} {a : d.Attacker} {z : Advice d}

@[expose] public def word (n i : Nat) : Bytes :=
  (List.range n).map fun j => if i.testBit j then 1 else 0

private theorem word_bit (n i j : Nat) (lt : j < n) :
    outputBit (8*j) (word n i) = i.testBit j := by
  rw [outputBit,show 8*j/8 = j by omega,show 8*j%8 = 0 by omega,word,
    List.getElem?_map,List.getElem?_range lt,Option.map_some,Option.getD_some]
  cases i.testBit j <;> rfl

@[expose] public def rows (n : Nat) (labels : List Bits) (idx : Bits → Nat) :=
  labels.map fun bits => (bits,word n (idx bits))

@[expose] public def circuit (w n : Nat) (labels : List Bits) (idx : Bits → Nat) : Round :=
  { blank with code := (compile w n (rows n labels idx)).code }

public theorem price (w n : Nat) (labels : List Bits) (idx : Bits → Nat) :
    (circuit w n labels idx).size ≤ Lookup.budget w n labels.length + 23 := by
  have h := size_le w n (rows n labels idx)
  rw [show (rows n labels idx).length = labels.length by simp only [rows,List.length_map]] at h
  have tag : indicesSize (#v[0,0,0] : Vector Nat 3).toList = 14 := by decide +kernel
  let r := compile w n (rows n labels idx)
  suffices indicesSize (r.code.flatMap fun p => [p.1,p.2]) ≤ Lookup.budget w n labels.length by
    change _ + indicesSize (#v[0,0,0] : Vector Nat 3).toList + 3 + 3 + 3 ≤ _
    rw [tag]
    exact Nat.add_le_add_right this 23
  exact Nat.le_trans (Nat.le_add_right _ _) h

private theorem match_label {xs ys : Bits} {w : Nat} (lx : xs.length = w)
    (ly : ys.length = w) (same : Agrees w xs ys) : xs = ys := by
  apply List.ext_getElem (lx.trans ly.symm)
  intro j hj hk
  have h := same j (by omega)
  simpa only [wire,List.getElem?_eq_getElem hj,List.getElem?_eq_getElem hk,Option.getD_some] using h

public theorem available (input : A → Bits) (head tail : List Nat) (n : Nat)
    (labels : List Bits) (idx : Bits → Nat) (width : ∀ x ∈ labels, x.length = head.length)
    (covers : ∀ u, Exact.tape head (input u) ∈ labels) :
    Available (lines (circuit head.length n labels idx) (head ++ tail) input) n
      (fun u => idx (Exact.tape head (input u))) := by
  let tab := rows n labels idx
  intro j
  refine ⟨stride tab.length * (8*j.val),?_⟩
  intro u
  let x := Exact.tape head (input u)
  let xs := Exact.tape (head ++ tail) (input u)
  have hx : x ∈ labels := covers u
  have left (i : Nat) (hi : i < head.length) : wire xs i = wire x i := by
    have len := width x hx
    have eq : xs = x ++ Exact.tape tail (input u) := List.map_append
    rw [eq,wire,List.getElem?_append_left (by omega)]
    rfl
  change wire (gates xs (network head.length tab 0 (8*n))) _ = (idx x).testBit j.val
  rw [Bool.eq_iff_iff,network_correct _ _ _ _ _ _ (by omega),Nat.zero_add]
  constructor
  · rintro ⟨p,mem,same,on⟩
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp mem
    have eq : x = y := match_label (width x hx) (width y hy)
      (fun i hi => (left i hi).symm.trans (same i hi))
    rw [eq,←word_bit n _ _ j.isLt]
    exact on
  · intro h
    exact ⟨(x,word n (idx x)),List.mem_map.mpr ⟨x,hx,rfl⟩,left,(word_bit _ _ _ j.isLt).trans h⟩

public theorem body (r : Round) (head tail : List Nat)
    (has : Body (lines blank tail (live a.val.length : Supported d plan q a z → Bits))) :
    Body (lines r (head ++ tail) (live a.val.length : Supported d plan q a z → Bits)) := by
  have lift (i : Nat) : ∃ j, ∀ v : Supported d plan q a z,
      wire (lines r (head ++ tail) (live a.val.length) v) j =
      wire (lines blank tail (live a.val.length) v) i := by
    let addr := if i < 2 then i else head.length + i
    refine ⟨r.code.length + addr,?_⟩
    intro v
    let t := live a.val.length v
    refine Eq.trans (wire_after (false :: true :: Exact.tape (head ++ tail) t) r.code addr) ?_
    unfold addr
    match i with
    | 0 | 1 => rfl
    | j+2 =>
      rw [ite_eq_right (by omega : ¬ j+2 < 2),←Nat.add_assoc]
      change wire (Exact.tape (head ++ tail) t) (head.length+j) = wire (Exact.tape tail t) j
      unfold Exact.tape wire
      rw [List.map_append,List.getElem?_append_right (by rw [List.length_map]; omega),
        List.length_map,Nat.add_sub_cancel_left]
  obtain ⟨tag,⟨i,wide⟩,digest⟩ := has
  obtain ⟨w,ew⟩ := lift i
  refine ⟨?_,⟨w,fun v => (ew v).trans (wide v)⟩,?_⟩
  · intro j
    obtain ⟨k,eq⟩ := tag j
    obtain ⟨l,read⟩ := lift k
    exact ⟨l,fun v => (read v).trans (eq v)⟩
  intro j b
  obtain ⟨k,eq⟩ := digest j b
  obtain ⟨l,read⟩ := lift k
  exact ⟨l,fun v h => (read v).trans (eq v h)⟩

end TlsAuthentication.Foundations.Signatures.Order.Source.Selector
