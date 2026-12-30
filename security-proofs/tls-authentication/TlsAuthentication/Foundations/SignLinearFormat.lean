module

public import TlsAuthentication.Foundations.SignLinearCompare
import all TlsAuthentication.Foundations.ExtractWire

/-!
# Layout of the pinned passive API encodings

A drain result has odd length nine, with its only two variable positions
both equal to the nonzero-length flag. A feed and an error inspection
have even length. In that case the width determines the error code,
and the middle tag bit distinguishes feed from error inspection.
-/

namespace TlsAuthentication.Foundations.Signatures.Order.Linear
open Targets Targets.Recorder Circuit Source Passive Experiment Spec.TlsConn

@[expose] public def digits (width : Nat) := (width-4)/2

@[expose] public def header (width : Nat) : Bits :=
  [false,false,false] ++ List.replicate (digits width) true ++ [false]

@[expose] public def scalar (width n : Nat) : Bits :=
  header width ++ (List.range (digits width)).map n.testBit

@[expose] public def drained (nonempty : Bool) : Bits :=
  [false,true,nonempty,true,false,nonempty,true,false,false]

@[expose] public def effective (r : Round) (past : Bits) : Nat :=
  min (readNat (gates past r.code) r.count) r.packet.length

@[expose] public def result (r : Round) (past : Bits) (width : Nat) : Nat :=
  if (control r past).testBit 1 then effective r past else if width = 10 then 5 else 0

private theorem integer (n : Nat) :
    clientReply (.ret (Int.ofNat n)) = scalar (2*n.log2+6) n ∧
    (clientReply (.ret (Int.ofNat n))).length = 2*n.log2 + 6 := by
  have fmt : clientReply (.ret (Int.ofNat n)) =
      [false,false,false] ++ natBits n := by
    simp [clientReply,intBits,Int.ofNat_eq_natCast]
  have len : digits (2*n.log2+6) = n.log2+1 := by unfold digits; omega
  rw [fmt]
  constructor
  · simp only [scalar,header,len,natBits,List.append_assoc]
  · simp only [natBits,List.length_append,List.length_cons,List.length_nil,
      List.length_replicate,List.length_map,List.length_range]
    omega

private theorem feed_eq (r : Round) (past : Bits) (tag : control r past = 2) :
    Passive.response r past = clientReply (.ret (Int.ofNat (effective r past))) := by
  simp only [Passive.response,request,tag,Command.call,beforeResult,packet,Oracle.payload,
    List.length_map,List.length_take,effective]
  rfl

private theorem drain_eq (r : Round) (past : Bits) (tag : control r past = 3) :
    Passive.response r past = drained (decide (0 < index r past)) := by
  simp only [Passive.response,request,tag,Command.call]
  cases index r past with
  | zero => decide +kernel
  | succ n =>
    rw [show decide (0 < n+1) = true by simp]
    change clientReply (.retBytes (-1) []) = drained true
    decide +kernel

private theorem error_eq (r : Round) (past : Bits) (tag : control r past = 4) :
    Passive.response r past = clientReply (.ret 0) ∨ Passive.response r past = clientReply (.ret 5) := by
  simp only [Passive.response,request,tag,Command.call,beforeResult]
  by_cases h : 0 < (if index r past % 2 = 0 then Int.ofNat (index r past / 2)
      else Int.negSucc (index r past / 2))
  · rw [ite_eq_left h]; exact .inl rfl
  · rw [ite_eq_right h]; exact .inr rfl

public theorem format {r : Round} {past : Bits} {width : Nat}
    (pass : 2 ≤ control r past ∧ control r past < 5)
    (len : (Passive.response r past).length = width) :
    Passive.response r past = (if width = 9 then drained (decide (0 < index r past))
      else scalar width (result r past width)) ∧
    digits width ≤ r.count.length + 3 := by
  rcases (show control r past = 2 ∨ control r past = 3 ∨ control r past = 4 by omega)
    with tag | tag | tag
  · have lt : effective r past < 2^r.count.length :=
      Nat.lt_of_le_of_lt (Nat.min_le_left _ _) (Authority.Extract.Replay.read_bound _ _)
    have bound : (effective r past).log2 ≤ r.count.length := by
      by_cases zero : effective r past = 0
      · rw [zero]; exact Nat.zero_le _
      exact Nat.le_of_lt ((Nat.log2_lt zero).mpr lt)
    rw [feed_eq _ _ tag,(integer _).2] at len
    rw [feed_eq _ _ tag,ite_eq_right (by omega : width ≠ 9),result,tag,
      ite_eq_left (by decide : (2 : Nat).testBit 1 = true),← len]
    exact ⟨(integer _).1,by unfold digits; omega⟩
  · rw [drain_eq _ _ tag] at len ⊢
    have eq : width = 9 := len.symm
    rw [eq,ite_eq_left rfl]
    exact ⟨rfl,by unfold digits; omega⟩
  · rcases error_eq _ _ tag with zero | five
    · rw [zero] at len ⊢
      have eq : width = 6 := len.symm.trans (by decide +kernel)
      rw [eq,result,tag,ite_eq_right (by decide : ¬(4 : Nat).testBit 1 = true)]
      split <;> first | contradiction | skip
      exact ⟨by decide +kernel,by unfold digits; omega⟩
    · rw [five] at len ⊢
      have eq : width = 10 := len.symm.trans (by decide +kernel)
      rw [eq,result,tag,ite_eq_right (by decide : ¬(4 : Nat).testBit 1 = true)]
      split <;> first | contradiction | skip
      exact ⟨by decide +kernel,by unfold digits; omega⟩

end TlsAuthentication.Foundations.Signatures.Order.Linear
