module

public import TlsAuthentication.Foundations.SignSourceTrace
import all TlsAuthentication.Foundations.ExtractWire
import all TlsAuthentication.Foundations.SignWireRead
import all TlsAuthentication.Foundations.LookupGates

/-!
# One NAND gate selects disclosures and idle steps

Every reachable client tag is below five. Only tag six has both high
bits set. The new circuit retains the source round's gate list, appends
one NAND gate, discards the packet and uses the low directory bits.
-/

namespace TlsAuthentication.Foundations.Signatures.Order.Source
open Targets Circuit Authority Authority.Extract Registers Online

variable {q : Resources}

public theorem tag_bits (r : Round) : r.tag.toList = [r.tag[0],r.tag[1],r.tag[2]] := by
  apply List.ext_getElem
  · simp
  intro i hi _
  rw [Vector.getElem_toList]
  rw [Vector.length_toList] at hi
  match i with
  | 0 | 1 | 2 => rfl
  | _+3 => omega

@[expose] public def select (r : Round) : Round :=
  ⟨r.code ++ [(r.tag[1],r.tag[2])],#v[0,0,0],[],[],[]⟩

@[expose] public def fields (q : Resources) (r : Round) : Outputs q :=
  ⟨#v[0,r.code.length+2,r.code.length+2],
    (r.argument.take (q.endpoint.log2+1)).map Nat.succ,[],[],
    by rw [List.length_map]; exact List.length_take_le _ _,Nat.zero_le _,Nat.zero_le _⟩

@[expose] public def ask (q : Resources) (r : Round) (pins : List Nat) : Ask q :=
  ⟨fields q r,Nat.zero_le _,pins⟩

@[expose] public def op (q : Resources) (r : Round) (pins : List Nat) :=
  (ask q r pins).query (select r)

private theorem low (bits : Bits) (xs : List Nat) {w : Nat}
    (fits : readNat bits xs < 2^w) :
    readNat bits (xs.take w) = readNat bits xs := by
  by_cases full : xs.length ≤ w
  · rw [List.take_of_length_le full]
  have eq := Replay.read_append bits (xs.take w) (xs.drop w)
  rw [List.take_append_drop,List.length_take,Nat.min_eq_left (by omega)] at eq
  cases small : readNat bits (xs.drop w) with
  | zero => rw [small,Nat.mul_zero,Nat.add_zero] at eq; exact eq.symm
  | succ n => rw [small,Nat.mul_succ] at eq; omega

private theorem shifted (bits : Bits) (b : Bool) (xs : List Nat) :
    readNat (b :: bits) (xs.map Nat.succ) = readNat bits xs := by
  induction xs with
  | nil => rfl
  | cons i is ih =>
    change 2 * readNat (b :: bits) (is.map Nat.succ) + (if wire bits i then 1 else 0) =
      2 * readNat bits is + (if wire bits i then 1 else 0)
    rw [ih]

private theorem registers (r : Round) (past : Bits) :
    gates past (select r).code =
      (!(wire (gates past r.code) r.tag[1] && wire (gates past r.code) r.tag[2])) ::
        gates past r.code := by
  simp only [gates,select,List.foldl_append,List.foldl_cons,List.foldl_nil]

private theorem get_tag (r : Round) (past : Bits) (limit : control r past < 7) :
    readNat (gates past (select r).code) (fields q r).tag.toList =
      if control r past = 6 then 6 else 7 := by
  have one : wire (gates past r.code) (r.code.length+1) = true :=
    Lookup.wire_after (false :: true :: past) r.code 1
  rw [registers]
  change 2*(2*(2*0+(if wire (gates past r.code) (r.code.length+1) then 1 else 0))+
    (if wire (gates past r.code) (r.code.length+1) then 1 else 0))+
    (if !(wire (gates past r.code) r.tag[1] && wire (gates past r.code) r.tag[2])
     then 1 else 0) = _
  rw [one]
  unfold control at limit ⊢
  rw [tag_bits] at limit ⊢
  simp only [readNat,List.foldr_cons,List.foldr_nil] at limit ⊢
  rcases Bool.eq_false_or_eq_true (wire (gates past r.code) r.tag[0]) with e | e <;>
    rcases Bool.eq_false_or_eq_true (wire (gates past r.code) r.tag[1]) with f | f <;>
    rcases Bool.eq_false_or_eq_true (wire (gates past r.code) r.tag[2]) with g | g <;>
    simp [e,f,g] at limit ⊢

public theorem op_read (q : Resources) (r : Round) (pins : List Nat) (bits : Bits)
    (room : bits.length ≤ q.endpoint*q.endpoint) :
    let m := Oracle.eval (op q r pins) bits
    let past := Exact.tape pins bits
    (control r past < 7 → m.tag = if control r past = 6 then 6 else 7) ∧
    (index r past ≤ q.endpoint → m.index = index r past) ∧ m.left = [] ∧ m.right = [] := by
  dsimp only
  refine ⟨?_,?_,rfl,rfl⟩
  · intro lim
    simp only [op,ask,Ask.query,Oracle.eval,Outputs.compile,Vector.toList_map,
      Registers.read_eq,clip_read _ _ room]
    exact get_tag r _ lim
  · intro lim
    simp only [op,ask,Ask.query,Oracle.eval,Outputs.compile,Registers.read_eq,
      clip_read _ _ room,registers,fields,shifted]
    exact low _ _ (Nat.lt_of_le_of_lt lim Nat.lt_log2_self)

end TlsAuthentication.Foundations.Signatures.Order.Source
