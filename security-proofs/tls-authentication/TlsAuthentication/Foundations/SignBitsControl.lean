module

public import TlsAuthentication.Foundations.SignBitsConflict
import all TlsAuthentication.Foundations.SignOnlineContext

/-! # The only variable fields of an actual signing request

One activity flag and one width flag supply all sixteen length bits.
The common 98 bytes carry no information, even if some requests omit
the message. Tests of digest bytes are required only where present.
-/

namespace TlsAuthentication.Foundations.Signatures.Order.BitsTest
open Targets Circuit Authority.Lookup

open Online (Supported live needed)
variable {Ω S : Type} {d : Deployment Ω S} {plan : ServicePlan S} {en : Enrollment Ω}
  {q : Resources} {a : d.Attacker} {z : Advice d} {depth base : Nat}

open Composition Experiment Targets.Recorder
variable {A : Type} {row : A → Supported d plan q a z} {ε : Rat} {flag : Bool}

variable {src : A → Bits} {m : A → Oracle.Move}

@[expose] public def active (m : A → Oracle.Move) : Bit A :=
  ⟨fun _ => True, fun u => (m u).left.length != 0⟩

@[expose] public def wide (m : A → Oracle.Move) : Bit A :=
  ⟨fun _ => True, fun u => (m u).left.length == 146⟩

@[expose] public def digest (m : A → Oracle.Move) :=
  (List.range 48).flatMap fun j => (List.range 8).map (octet (fun u => (m u).left) (98+j))

@[expose] public def control (q : Resources) (m : A → Oracle.Move) :=
  digits 3 (fun u => (m u).tag) ++ digits (q.endpoint.log2+1) (fun u => (m u).index) ++
    (active m :: wide m :: digest m)

public theorem expand (fmt : ∀ u, Online.Format (m u).left)
    (h : Simple src (control q m) depth) :
    Simple src (left q m) depth := by
  intro f mem
  rcases List.mem_append.mp mem with front | packet
  · exact h f (List.mem_append_left _ front)
  rcases List.mem_append.mp packet with len | body
  · obtain ⟨i,rfl⟩ := List.mem_ofFn.mp len
    change Reads src (fun u => (m u).left.length.testBit i.val) depth (fun _ => True)
    have eq : (fun u => (m u).left.length.testBit i.val) =
        if i.val = 4 then (wide m).value
        else if (130 : Nat).testBit i.val then (active m).value else (fun _ => false) := by
      funext u
      rw [Online.length_bit (fmt u).length i]
      split <;> try rfl
      split <;> rfl
    rw [eq]
    split
    · exact h (wide m) (List.mem_append_right _ (List.mem_cons_of_mem _ List.mem_cons_self))
    split
    · exact h (active m) (List.mem_append_right _ List.mem_cons_self)
    exact fixed_bit (fun _ _ _ _ => rfl)
  obtain ⟨j,hj,mapped⟩ := List.mem_flatMap.mp body
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp mapped
  by_cases small : j < 98
  · apply fixed_bit
    intro u v hu hv
    change j < (m u).left.length at hu
    change j < (m v).left.length at hv
    simp only [octet,List.getElem?_eq_getElem hu,List.getElem?_eq_getElem hv,
      Option.getD_some,Online.initial (fmt u) small hu,Online.initial (fmt v) small hv]
  have lt := List.mem_range.mp hj
  exact h _ (List.mem_append_right _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
    (List.mem_flatMap.mpr ⟨j-98,List.mem_range.mpr (by omega),
      List.mem_map.mpr ⟨b,hb,by rw [Nat.add_sub_of_le (by omega : 98 ≤ j)]⟩⟩))))

private theorem easy_digits {width : Nat} {get : A → Nat}
    (eq : ∀ u v, get u = get v) : Simple src (digits width get) depth := by
  intro f hf
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hf
  exact fixed_bit (fun u v _ _ => congrArg (fun n : Nat => n.testBit i.val) (eq u v))

private theorem easy_packet {w : Nat} {get : A → Bytes}
    (eq : ∀ u v, get u = get v) : Simple src (bytes w get) depth := by
  intro f hf
  rcases List.mem_append.mp hf with len | packet
  · exact easy_digits (get := fun u => (get u).length)
      (fun u v => congrArg List.length (eq u v)) f len
  obtain ⟨j,_,mem⟩ := List.mem_flatMap.mp packet
  obtain ⟨b,_,rfl⟩ := List.mem_map.mp mem
  exact fixed_bit (fun u v _ _ => congrArg (fun bs : Bytes =>
    (bs[j]?.getD 0).toNat.testBit b) (eq u v))

public theorem constant_left (eq : ∀ u v, m u = m v) :
    Testable depth base src (left q m) := by
  refine ⟨[],Nat.zero_le _,?_⟩
  intro f hf
  rcases List.mem_append.mp hf with front | packet
  · rcases List.mem_append.mp front with tag | idx
    · exact easy_digits (get := fun u => (m u).tag)
        (fun u v => congrArg Oracle.Move.tag (eq u v)) f tag
    exact easy_digits (get := fun u => (m u).index)
      (fun u v => congrArg Oracle.Move.index (eq u v)) f idx
  exact easy_packet (get := fun u => (m u).left)
    (fun u v => congrArg Oracle.Move.left (eq u v)) f packet

public theorem constant_right {w : Nat} (eq : ∀ u v, (m u).right = (m v).right) :
    Testable depth base src (right w m) :=
  ⟨[],Nat.zero_le _,easy_packet eq⟩

end TlsAuthentication.Foundations.Signatures.Order.BitsTest
