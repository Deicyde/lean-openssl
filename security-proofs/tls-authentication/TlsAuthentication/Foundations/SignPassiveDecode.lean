module

public import TlsAuthentication.Foundations.SignPassiveSignal

/-!
# API reply bits without a packet or credential lookup table

Only the high-level command, count and argument registers matter.
A drain tests whether its length is zero. A getError tests parity
and whether the remaining bits are nonzero. A feed returns the size
after truncation to the packet capacity.
-/

namespace TlsAuthentication.Foundations.Signatures.Order.Passive
open Targets Targets.Recorder Circuit Experiment Spec.TlsConn Source

namespace Signal

@[expose] public def nonzero (xs : List Signal) : List Nat → Signal
  | [] => bit false
  | i :: is => choose (get xs i) (bit true) (nonzero xs is)

public theorem nonzero_ok (input : Bits) (xs : List Signal) (is : List Nat) :
    eval input (nonzero xs is) = true ↔ 0 < readNat (xs.map (eval input)) is := by
  induction is with
  | nil => simp [nonzero,eval_bit,readNat]
  | cons i is ih =>
    rw [nonzero,eval_choose,eval_get,eval_bit]
    change _ ↔ 0 < 2 * readNat (xs.map (eval input)) is +
      (if wire (xs.map (eval input)) i then 1 else 0)
    split <;> simp [ih] <;> omega

@[expose] public def positive (xs : List Signal) : List Nat → Signal
  | [] => bit false
  | i :: is => choose (get xs i) (bit false) (nonzero xs is)

@[expose] public def signed (n : Nat) :=
  if n % 2 = 0 then Int.ofNat (n / 2) else Int.negSucc (n / 2)

public theorem positive_ok (input : Bits) (xs : List Signal) (is : List Nat) :
    eval input (positive xs is) = true ↔ 0 < signed (readNat (xs.map (eval input)) is) := by
  cases is with
  | nil => simp [positive,eval_bit,signed,readNat]
  | cons i is =>
    rw [positive,eval_choose,eval_get,eval_bit]
    change _ ↔ 0 < signed (2*readNat (xs.map (eval input)) is +
      (if wire (xs.map (eval input)) i then 1 else 0))
    split <;> simp [signed,nonzero_ok,Int.ofNat_eq_natCast] <;> split <;> omega

@[expose] public def decode (r : Round) (xs : List Signal) (k : Bits → Signal) : Signal :=
  branch xs r.tag.toList fun tag =>
    match tag with
    | 2 => branch xs r.count fun n => k (clientReply (.ret (↑(min n r.packet.length : Nat))))
    | 3 => choose (nonzero xs r.argument)
        (k (clientReply (.retBytes (-1) []))) (k (clientReply (.retBytes 0 [])))
    | 4 => choose (positive xs r.argument) (k (clientReply (.ret 0))) (k (clientReply (.ret 5)))
    | _ => k (clientReply (.ret (-1)))

public theorem decode_ok (input : Bits) (past : List Signal) (r : Round) (k : Bits → Signal) :
    eval input (decode r (regs past r) k) =
      eval input (k (response r (past.map (eval input)))) := by
  rw [decode,branch_ok,regs_ok]
  unfold response request Source.control
  dsimp only
  split
  · rename_i ht
    rw [ht,branch_ok,regs_ok]
    simp only [Command.call,beforeResult,packet,Oracle.payload,List.length_map,List.length_take]
  · rename_i ht
    rw [ht,eval_choose]
    simp only [nonzero_ok,regs_ok]
    unfold index
    cases n : readNat (gates (past.map (eval input)) r.code) r.argument with
    | zero => rw [ite_eq_right (by omega)]; rfl
    | succ n => rw [ite_eq_left (by omega)]; rfl
  · rename_i ht
    rw [ht,eval_choose]
    simp only [positive_ok,regs_ok]
    simp only [Command.call,beforeResult,signed,index]
    split <;> rename_i eq <;> simp only [eq,↓reduceIte] <;> split <;> rfl
  · split <;> first | contradiction | rfl

end Signal
end TlsAuthentication.Foundations.Signatures.Order.Passive
