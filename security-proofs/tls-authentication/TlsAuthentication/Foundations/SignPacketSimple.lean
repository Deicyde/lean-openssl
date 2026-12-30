module

public import TlsAuthentication.Foundations.SignPacketOffset

/-!
# Adaptive reads of all terminal scheme and signature columns

Resolve an offset once per path. For one signature or length bit,
one further read suffices. For a scheme bit, an upper-byte flag chooses
the final read. Both statements use the very same common computation.
-/

namespace TlsAuthentication.Foundations.Signatures.Order.SignPacket
open Targets Circuit Online BitsTest Authority.Lookup

variable {Ω S A : Type} {d : Deployment Ω S} {plan : ServicePlan S}
  {en : Enrollment Ω} {q : Resources} {a : d.Attacker} {z : Advice d}
  {row : A → Supported d plan q a z} {src : A → Bits} {depth k width base : Nat}

private theorem Material.at_offset (env : Conditional.Environment d plan en q)
    (material : Material row src) {P : A → Prop} {pos : Nat}
    (same : ∀ u, P u → offset (row u) = pos) (j : Nat) (b : Fin 8)
    (valid : ∀ u, P u → j < 8 + (needed a.val.length (row u)).right.length) :
    ∃ i, ∀ u, P u → wire (src u) i = flag (row u) j b.val := by
  obtain ⟨i,h⟩ := material (pos+j) b
  refine ⟨i,?_⟩
  intro u hu
  have hit := within env (row u) (valid u hu)
  rw [same u hu] at hit
  rw [h u hit,flag,octet,same u hu]

private theorem raw_bit (env : Conditional.Environment d plan en q)
    (material : Material row src) (addr : Address row src k) (room : k+1 ≤ depth)
    {want : A → Bool} {care : A → Prop} (j : Nat) (b : Fin 8)
    (valid : ∀ u, care u → j < 8 + (needed a.val.length (row u)).right.length)
    (copy : ∀ u, care u → flag (row u) j b.val = want u) :
    BitsTest.Reads src want depth care := by
  refine addr.read room ?_
  intro n hn P incl pos same
  obtain ⟨i,read⟩ := material.at_offset env same j b (fun u hu => valid u (incl u hu))
  cases n with
  | zero => omega
  | succ n =>
    refine ⟨i,fun _ => fixed_bit ?_⟩
    intro u v hu hv
    have current x (hx : P x) := (read x hx).trans (copy x (incl x hx))
    exact (current u hu.1).symm.trans ((hu.2.trans hv.2.symm).trans (current v hv.1))

public theorem simple_right (env : Conditional.Environment d plan en q)
    (material : Material row src) (addr : Address row src k) (room : k+1 ≤ depth) :
    Simple src (right width (needed a.val.length ∘ row)) depth := by
  intro f hf
  rcases List.mem_append.mp hf with len | byte
  · obtain ⟨j,rfl⟩ := List.mem_ofFn.mp len
    refine raw_bit env material addr room (if j.val < 8 then 7 else 6) ⟨j.val%8,by omega⟩
      (fun u _ => by split <;> omega) ?_
    exact fun u _ => length_bit env (row u) j
  obtain ⟨j,_,mem⟩ := List.mem_flatMap.mp byte
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp mem
  refine raw_bit env material addr room (8+j) ⟨b,List.mem_range.mp hb⟩
    (fun u hu => Nat.add_lt_add_left hu _) ?_
  intro u hu
  change j < (needed a.val.length (row u)).right.length at hu
  simp only [flag,right_byte env (row u) j hu,BitsTest.octet,Function.comp_apply,
    List.getElem?_eq_getElem hu,Option.getD_some]

public theorem simple_tag (env : Conditional.Environment d plan en q)
    (material : Material row src) (addr : Address row src k) (room : k+2 ≤ depth) :
    Simple src (digits 3 (fun u => (needed a.val.length (row u)).tag)) depth := by
  intro f hf
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hf
  refine addr.read room ?_
  intro n hn P _ pos same
  have high (b : Fin 8) := material.at_offset env same 4 b (fun _ _ => by omega)
  have low (b : Fin 8) := material.at_offset env same 5 b (fun _ _ => by omega)
  obtain ⟨i,which⟩ := high ⟨3,by decide⟩
  match n with
  | 0 | 1 => omega
  | n+2 =>
    refine ⟨i,?_⟩
    intro branch
    have next : ∃ p, ∀ u, P u → wire (src u) i = branch →
        (needed a.val.length (row u)).tag.testBit j.val =
         decodeBit j.val (wire (src u) p) branch (wire (src u) p) (wire (src u) p) := by
      cases branch with
      | false =>
        obtain ⟨p,h⟩ := high ⟨0,by decide⟩
        refine ⟨p,?_⟩
        intro u hu eq
        have h3 : flag (row u) 4 3 = false := (which u hu).symm.trans eq
        rw [←tag_bit env (row u) j,h3,h u hu]
        rfl
      | true =>
        obtain ⟨p,h⟩ := low ⟨if j.val = 0 then 0 else 1,by split <;> decide⟩
        refine ⟨p,?_⟩
        intro u hu eq
        have h3 : flag (row u) 4 3 = true := (which u hu).symm.trans eq
        rw [←tag_bit env (row u) j,h3,h u hu]
        by_cases zero : j.val = 0 <;> simp only [decodeBit,zero,↓reduceIte]
    obtain ⟨p,h⟩ := next
    refine ⟨p,fun _ => fixed_bit ?_⟩
    intro u v hu hv
    change (needed a.val.length (row u)).tag.testBit j.val =
      (needed a.val.length (row v)).tag.testBit j.val
    rw [h u hu.1.1 hu.1.2,h v hv.1.1 hv.1.2,hu.2,hv.2]

public theorem testable (env : Conditional.Environment d plan en q)
    {code : Code} (fit : code.length ≤ base)
    (material : Material row (fun u => gates (live a.val.length (row u)) code))
    (addr : Address row (fun u => gates (live a.val.length (row u)) code) k)
    (room : k+2 ≤ depth) :
    Testable depth base (live a.val.length ∘ row)
      (digits 3 (fun u => (needed a.val.length (row u)).tag)) ∧
    Testable depth base (live a.val.length ∘ row)
      (right width (needed a.val.length ∘ row)) :=
  ⟨⟨code,fit,simple_tag env material addr room⟩,
    ⟨code,fit,simple_right env material addr (by omega)⟩⟩

end TlsAuthentication.Foundations.Signatures.Order.SignPacket
