module

public import TlsAuthentication.Foundations.SignServiceCircuits
public import TlsAuthentication.Foundations.SignSourceActual
public import TlsAuthentication.Foundations.SignOnline
import all TlsAuthentication.Foundations.LookupBytes
import all TlsAuthentication.Targets.Adversary
import all tls.Connection

/-!
# Parsing the public network tape up to a reached position

A reached frame gives the initial public input and exactly one reply
per prior command. Read each field's actual width. All parsing lemmas
allow an arbitrary suffix, so no future boundary or reply is needed.
-/

namespace TlsAuthentication.Foundations.Signatures.Order.ServiceRun
open Targets Circuit Experiment Spec.TlsConn Source

/-- Width of the low-bit-first binary payload of a natural number. -/
@[expose] public def width : Bits → Nat
  | true :: tail => width tail + 1
  | _ => 0

private theorem unary (n : Nat) (tail : Bits) :
    width (List.replicate n true ++ false :: tail) = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ,List.cons_append,width,ih]

@[expose] public def readNumber (bs : Bits) : Nat × Bits :=
  let n := width bs
  let payload := bs.drop (n+1)
  (readNat payload (List.range n),payload.drop n)

private theorem numerical (n w : Nat) (rest : Bits) (small : n < 2^w) :
    readNat ((List.range w).map n.testBit ++ rest) (List.range w) = n := by
  apply Authority.Lookup.read_exact
  · rwa [List.length_range]
  intro i hi
  rw [List.getElem_range,wire,List.getElem?_append_left (by simpa using hi),
    List.getElem?_map,List.getElem?_eq_getElem hi,List.getElem_range]
  rfl

public theorem number_read (n : Nat) (rest : Bits) :
    readNumber (natBits n ++ rest) = (n,rest) := by
  let w := n.log2 + 1
  have len : (List.replicate w true ++ [false]).length = w+1 := by simp
  have count : ((List.range w).map n.testBit).length = w := by simp
  have prefixWidth : width (natBits n ++ rest) = w := by
    simp only [natBits,List.append_assoc,List.cons_append,List.nil_append]
    exact unary _ _
  rw [readNumber,prefixWidth]
  rw [natBits,List.append_assoc (List.replicate _ _ ++ [false]),List.drop_left' len,
    List.drop_left' count,numerical _ _ _ Nat.lt_log2_self]

/-- Skip one network byte-vector response including its length. -/
@[expose] public def skipBytes (bs : Bits) : Bits :=
  let pair := readNumber bs
  pair.2.drop (pair.1 * 8)

public theorem bytes_read (bytes : Bytes) (rest : Bits) :
    skipBytes (octets bytes ++ rest) = rest := by
  have len : (bytes.flatMap (fun b => (List.range 8).map b.toNat.testBit)).length =
      bytes.length * 8 := by
    induction bytes with
    | nil => rfl
    | cons x xs ih =>
      rw [List.flatMap_cons,List.length_append,List.length_map,List.length_range,ih,
        List.length_cons,Nat.succ_mul,Nat.add_comm]
  rw [skipBytes,octets,vectorBits,List.append_assoc,number_read]
  exact List.drop_left' len

/-- All three API responses carry a signed integer first. The two
discriminants determine whether a count or a byte vector follows. -/
@[expose] public def skipClient : Bits → Bits
  | false :: false :: _ :: rest => (readNumber rest).2
  | false :: true :: _ :: rest => skipBytes (readNumber rest).2
  | true :: false :: _ :: rest => (readNumber (readNumber rest).2).2
  | _ => []

public theorem result_read (result : Result) (rest : Bits) :
    skipClient (clientReply result ++ rest) = rest := by
  cases result <;>
    simp only [clientReply,intBits,List.append_assoc,List.cons_append,List.nil_append,
      skipClient,number_read,bytes_read]

/-- At reached positions, control 5 is a service request, control 6 a
credential disclosure. Both have length-prefixed octet replies. -/
@[expose] public def advanceTape (r : Round) (past remaining : Bits) : Bits × Bits :=
  let tail := if control r past < 5 then skipClient remaining else skipBytes remaining
  (past ++ remaining.take (remaining.length - tail.length),tail)

public theorem advance_client {r : Round} {past : Bits} (tag : control r past < 5)
    (result : Result) (rest : Bits) :
    advanceTape r past (clientReply result ++ rest) = (past ++ clientReply result,rest) := by
  simp only [advanceTape,tag,↓reduceIte,result_read,List.length_append,
    Nat.add_sub_cancel,List.take_left]

public theorem advance_bytes {r : Round} {past : Bits} (tag : 5 ≤ control r past)
    (bytes : Bytes) (rest : Bits) :
    advanceTape r past (octets bytes ++ rest) = (past ++ octets bytes,rest) := by
  simp only [advanceTape,Nat.not_lt.mpr tag,↓reduceIte,bytes_read,List.length_append,
    Nat.add_sub_cancel,List.take_left]

end TlsAuthentication.Foundations.Signatures.Order.ServiceRun
