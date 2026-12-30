module

public import TlsAuthentication.Foundations.SignObsFlight
public import TlsAuthentication.Foundations.SignRunRead
import all TlsAuthentication.Foundations.SignRunRead
import all TlsAuthentication.Foundations.SignGeneralScript
import all TlsAuthentication.Foundations.SignGeneralQuestion

/-! # Decode a chronological signing-oracle answer

The read takes a bit string with an arbitrary suffix. A failed
signature and an absent credential both consume just the failure bit.
A successful answer leaves the next field untouched.
-/

namespace TlsAuthentication.Foundations.Signatures.Order.Observed
open Targets Circuit Authority.Lookup BitsTest
open Online (Supported live needed)

open Composition Experiment Service Spec.TlsConn Spec.TlsClient Spec.Tlsext Spec.Tls13
open Origins.SessionCut.Batch

variable {Ω S : Type} {d : Deployment Ω S} {plan : ServicePlan S} {en : Enrollment Ω}
  {srv : Server S} {st mid : S} {slot : Slot} {draft : Draft} {p : PublicInput}
  {offer : ClientHello} {hello : Incoming} {suite : Suite}
  {shared coins output reply packet : Bytes} {entries : History} {id : Nat}

attribute [local irreducible] Service.sealRecords Channel.serverExchange


@[expose] public def readData : Nat → Bits → Bytes
  | 0, _ => []
  | n+1, bs => UInt8.ofNat (readNat bs (List.range 8)) :: readData n (bs.drop 8)

private theorem exactData (out : Bytes) (rest : Bits) :
    readData out.length
      (out.flatMap (fun b => (List.range 8).map b.toNat.testBit) ++ rest) = out := by
  induction out with
  | nil => rfl
  | cons b bs ih =>
    have len : ((List.range 8).map b.toNat.testBit).length = 8 := by simp
    rw [List.length_cons,readData,List.flatMap_cons,List.append_assoc,
      ServiceRun.numerical _ _ _ b.toNat_lt,List.drop_left' len,ih]
    simp

@[expose] public def decode : Bits → Option Bytes × Bits
  | true :: bs =>
    let data := ServiceRun.readNumber bs
    (some (readData (min data.1 (data.2.length/8)) data.2),data.2.drop (data.1*8))
  | false :: tail => (none,tail)
  | [] => (none,[])

public theorem decode_success (out : Bytes) (tail : Bits) :
    decode ((true :: octets out) ++ tail) = (some out,tail) := by
  have len : (out.flatMap (fun b => (List.range 8).map b.toNat.testBit)).length =
      out.length*8 := by
    induction out with
    | nil => rfl
    | cons b bs ih =>
      rw [List.flatMap_cons,List.length_append,List.length_map,List.length_range,
        ih,List.length_cons,Nat.succ_mul,Nat.add_comm]
  rw [List.cons_append,decode,octets,vectorBits,List.append_assoc,ServiceRun.number_read]
  dsimp only
  rw [List.length_append,len,Nat.min_eq_left (by omega),exactData,List.drop_left' len]

public theorem decode_disclose (pub : PublicInput) (key : Key)
    (sk : Option Bytes) (tail : Bits) :
    decode ((disclose pub key sk).2 ++ tail) = (sk,tail) := by
  cases sk with
  | none => rfl
  | some bytes => exact decode_success bytes tail

public theorem decode_response (h : History) (tail : Bits) :
    (decode (response h ++ tail)).2 = tail := by
  cases h with
  | nil => rfl
  | cons head =>
    cases head with
    | sign op => exact congrArg Prod.snd (decode_success op.output tail)
    | _ => rfl

end TlsAuthentication.Foundations.Signatures.Order.Observed
