module

public import TlsAuthentication.Foundations.SignObsReply
import all TlsAuthentication.Targets.Adversary
import all tls.Config
import all tls.Wire

/-!
# Reading the vectors used by the public TLS input

Every element in these vectors consumes at least one bit. Reject a
claimed count larger than the remaining tape before iterating.
-/

namespace TlsAuthentication.Foundations.Signatures.Order.ServiceRun
open Targets Circuit Spec.TlsConn

@[expose] public def readOctets (bs : Bits) : Option (Bytes × Bits) :=
  let (out,tail) := Observed.decode (true :: bs)
  out.map fun data => (data,tail)

public theorem read_octets (data : Bytes) (tail : Bits) :
    readOctets (octets data ++ tail) = some (data,tail) := by
  have yes := Observed.decode_success data tail
  rw [List.cons_append] at yes
  rw [readOctets,yes]
  rfl

@[expose] public def readWord (bs : Bits) : Option (UInt16 × Bits) :=
  let (v,rest) := readNumber bs
  some (UInt16.ofNat v,rest)

public theorem read_word (v : UInt16) (tail : Bits) :
    readWord (natBits v.toNat ++ tail) = some (v,tail) := by
  rw [readWord,number_read]
  simp

variable {α : Type}

@[expose] public def readItems (one : Bits → Option (α × Bits)) :
    Nat → Bits → Option (List α × Bits)
  | 0, bs => some ([],bs)
  | n+1, bs => do
    let (v,rest) ← one bs
    let (vs,tail) ← readItems one n rest
    return (v :: vs,tail)

@[expose] public def readVector (one : Bits → Option (α × Bits)) (bs : Bits) :
    Option (List α × Bits) :=
  let (n,rest) := readNumber bs
  if n ≤ rest.length then readItems one n rest else none

public theorem read_vector {one : Bits → Option (α × Bits)} {encode : α → Bits}
    (xs : List α) (tail : Bits)
    (positive : ∀ v, 0 < (encode v).length)
    (correct : ∀ v ∈ xs, ∀ rest, one (encode v ++ rest) = some (v,rest)) :
    readVector one (vectorBits encode xs ++ tail) = some (xs,tail) := by
  have enough : xs.length ≤ (xs.flatMap encode ++ tail).length := by
    clear correct
    induction xs with
    | nil => exact Nat.zero_le _
    | cons v vs ih =>
      rw [List.length_cons,List.flatMap_cons,List.append_assoc,List.length_append]
      have := positive v
      omega
  rw [readVector,vectorBits,List.append_assoc,number_read]
  dsimp only
  rw [ite_eq_left enough]
  clear enough
  induction xs with
  | nil => rfl
  | cons v vs ih =>
    rw [List.length_cons,readItems,List.flatMap_cons,List.append_assoc,
      correct v List.mem_cons_self]
    have ih' := ih (fun x hx => correct x (List.mem_cons_of_mem _ hx))
    simp only [Bind.bind,Option.bind,ih',Pure.pure]

public theorem read_words (words : List UInt16) (tail : Bits) :
    readVector readWord (vectorBits (fun v => natBits v.toNat) words ++ tail) =
      some (words,tail) := by
  apply read_vector
  · intro v; simp [natBits]; omega
  · exact fun v _ => read_word v

public theorem read_arrays (data : List Bytes) (tail : Bits) :
    readVector readOctets (vectorBits octets data ++ tail) = some (data,tail) := by
  apply read_vector
  · intro v; simp [octets,vectorBits,natBits]; omega
  · exact fun v _ => read_octets v

end TlsAuthentication.Foundations.Signatures.Order.ServiceRun
