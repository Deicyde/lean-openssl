module

public import TlsAuthentication.Foundations.SignLinearCompile
import all TlsAuthentication.Foundations.SignSourceSelect
import all TlsAuthentication.Foundations.CaExactWires
import all TlsAuthentication.Foundations.Lookup

/-!
# From shared registers to a metered signing instruction

The gate count is linear. The description additionally pays for each
wire address in the game's variable-length code. This estimate is
determined by the public width and the network program alone.
-/

namespace TlsAuthentication.Foundations.Signatures.Order.Linear
open Targets Circuit Source Authority

@[expose] public def charge (q : Resources) (width : Nat) (rs : Program) (r : Round) :=
  let n := gatesNeeded rs r
  Lookup.addressCost (2*(n+1)) (width+1+n) + Lookup.addressCost 3 (n+2) +
    Lookup.addressCost (min (q.endpoint.log2+1) r.argument.length) (width+2+n) + 32

@[expose] public def reroute (r : Round) (code : Lookup.Code) (pin : Nat → Nat) : Round :=
  ⟨code,r.tag.map pin,r.argument.map pin,[],[]⟩

@[expose] public def instruction (q : Resources) (t : Round) : Oracle.Instruction :=
  ⟨(Source.fields q t).source (Source.select t),Online.blank⟩

private theorem direct (q : Resources) (t : Round) (xs : Bits) :
    let m := Oracle.eval (instruction q t) xs
    (control t xs < 7 → m.tag = if control t xs = 6 then 6 else 7) ∧
    (index t xs ≤ q.endpoint → m.index = index t xs) := by
  exact ⟨get_tag (q := q) t xs,fun lim => by
    simp only [instruction,Oracle.eval,Registers.Outputs.source,Source.fields,registers,shifted]
    exact low _ _ (Nat.lt_of_le_of_lt lim Nat.lt_log2_self)⟩

private theorem count_cost {code : Lookup.Code} {m n : Nat}
    (bound : Lookup.Uses code m) (len : code.length ≤ n) :
    indicesSize (Registers.operands code) ≤ Lookup.addressCost (2*n) m := by
  refine Nat.le_trans (Lookup.cost_le _ _ m (Lookup.operand_length code) ?_)
    (Lookup.addressCost_mono (Nat.mul_le_mul_left _ len) (Nat.le_refl _))
  intro i mem
  obtain ⟨pair,hp,idx⟩ := List.mem_flatMap.mp mem
  rcases List.mem_cons.mp idx with rfl | right
  · exact (bound pair hp).1
  rw [List.mem_singleton.mp right]
  exact (bound pair hp).2

public theorem price (q : Resources) {width : Nat} {rs : Program} {r : Round}
    {code : Lookup.Code} {pin : Nat → Nat}
    (size : code.length ≤ gatesNeeded rs r) (uses : Lookup.Uses code (width+1+code.length))
    (limit : ∀ j, pin j ≤ width+1+code.length) :
    (instruction q (reroute r code pin)).size ≤ charge q width rs r := by
  let n := gatesNeeded rs r
  let t := reroute r code pin
  let o := Source.fields q t
  let u := Source.select t
  have fee : Lookup.Uses u.code (width+1+n) := by
    apply Lookup.Uses.append (uses.weaken (by unfold n; omega))
    intro pair mem
    rw [List.mem_singleton.mp mem]
    simp only [t,reroute,Vector.getElem_map]
    exact ⟨Nat.le_trans (limit _) (by unfold n; omega),Nat.le_trans (limit _) (by unfold n; omega)⟩
  have total := count_cost fee (n := n+1) (by
    simp only [u,Source.select,List.length_append,List.length_singleton,t,reroute]
    exact Nat.succ_le_succ size)
  have tag := Lookup.cost_le o.tag.toList 3 (n+2) Vector.length_toList (by
    intro j mem
    change j ∈ [0,code.length+2,code.length+2] at mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    unfold n; omega)
  have arg := Lookup.cost_le o.index (min (q.endpoint.log2+1) r.argument.length) (width+2+n)
    (by simp only [o,Source.fields,t,reroute,List.length_map,List.length_take]) (by
      intro j mem
      obtain ⟨k,inside,rfl⟩ := List.mem_map.mp mem
      have old : k ∈ r.argument.map pin := List.mem_of_mem_take inside
      obtain ⟨x,_,rfl⟩ := List.mem_map.mp old
      have := limit x
      unfold n; omega)
  have blank : Online.blank.size = 26 := by decide +kernel
  change indicesSize (Registers.operands u.code) + indicesSize o.tag.toList +
    indicesSize o.index + 3 + 3 + Online.blank.size ≤ _
  unfold charge
  dsimp only
  unfold n at *
  omega

public theorem produce {A : Type} (q : Resources) (rs : Program) (r : Round)
    {width : Nat} {past live : A → Bits} (span : ∀ u, (past u).length = width)
    (init : ∀ u, ∃ suffix, live u = past u ++ suffix) (uniform : Uniform rs past) :
    ∃ op : Oracle.Instruction, op.first.code.length ≤ gatesNeeded rs r + 1 ∧
      op.size ≤ charge q width rs r ∧ ∀ u,
      let xs := Passive.compute rs (past u)
      let m := Oracle.eval op (live u)
      (control r xs < 7 → m.tag = if control r xs = 6 then 6 else 7) ∧
      (index r xs ≤ q.endpoint → m.index = index r xs) := by
  obtain ⟨code,pin,len,used,limit,sound⟩ := compile rs r span init uniform
  let t := reroute r code pin
  refine ⟨instruction q t,?_,price q len used limit,?_⟩
  · change (code ++ [(t.tag[1],t.tag[2])]).length ≤ _
    rw [List.length_append,List.length_singleton]
    exact Nat.succ_le_succ len
  intro u
  have ok := direct q t (live u)
  have tag : control t (live u) = control r (Passive.compute rs (past u)) := by
    simp only [Source.control,t,reroute,Vector.toList_map]
    exact Exact.read_eq _ _ pin (sound u) _
  have idx : index t (live u) = index r (Passive.compute rs (past u)) :=
    Exact.read_eq _ _ pin (sound u) _
  dsimp only at ok
  rw [tag,idx] at ok
  exact ok

end TlsAuthentication.Foundations.Signatures.Order.Linear
