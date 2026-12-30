module

public import TlsAuthentication.Foundations.SignRunPublic
public import TlsAuthentication.Foundations.PKI
import all TlsAuthentication.Targets.Adversary
import all TlsAuthentication.Foundations.PKI

/-!
# Decode the auxiliary fields of the CA game

The public book contributes roots, intermediates and pairs of DER
encodings. Consume exactly these fields and keep the remaining tape.
The credential vector has one presence flag per directory entry.
-/

namespace TlsAuthentication.Foundations.Authority.Machine
open Targets Circuit Signatures.Order.ServiceRun

private theorem mapped {α β : Type} (f : α → β) (encode : β → Bits) (xs : List α) :
    vectorBits (fun x => encode (f x)) xs = vectorBits encode (xs.map f) := by
  simp only [vectorBits,List.length_map,List.flatMap_map]

@[expose] public def readPair (bs : Bits) : Option ((Bytes × Bytes) × Bits) := do
  let (issuer,data) ← readOctets bs
  let (child,tail) ← readOctets data
  return ((issuer,child),tail)

private theorem pairs (xs : List Issuance) (tail : Bits) :
    readVector readPair (vectorBits (fun e => octets e.issuer ++ octets e.child) xs ++ tail) =
      some (xs.map (fun e => (e.issuer,e.child)),tail) := by
  rw [mapped (fun e : Issuance => (e.issuer,e.child))
    (fun pair => octets pair.1 ++ octets pair.2) xs]
  apply read_vector
  · intro v
    simp only [List.length_append,octets,vectorBits,natBits,List.length_cons,List.length_nil]
    omega
  intro v _ rest
  simp only [readPair,List.append_assoc,read_octets,Bind.bind,Option.bind,Pure.pure]

@[expose] public def skipBook (bs : Bits) : Option Bits := do
  let (_,data) ← readVector readOctets bs
  let (_,data) ← readVector readOctets data
  let (_,tail) ← readVector readPair data
  return tail

public theorem skip_book (book : Authority) (tail : Bits) :
    skipBook (book.publicBits ++ tail) = some tail := by
  simp only [skipBook,publicBits,List.append_assoc,read_arrays,pairs,Bind.bind,Option.bind,
    Pure.pure]

@[expose] public def readCredential : Bits → Option (Option Bytes × Bits)
  | [] => none
  | false :: tail => some (none,tail)
  | true :: bs => do
    let (data,tail) ← readOctets bs
    return (some data,tail)

@[expose] public def credentialField : Option Bytes → Bits
  | none => [false]
  | some data => true :: octets data

public theorem read_credentials (directory : List Grant) (cred : Key → Option Bytes)
    (tail : Bits) :
    readVector readCredential
      (vectorBits (fun g => credentialField (cred g.key)) directory ++ tail) =
      some (directory.map (fun g => cred g.key),tail) := by
  rw [mapped (fun g : Grant => cred g.key) credentialField directory]
  apply read_vector
  · intro v; cases v <;> exact Nat.zero_lt_succ _
  intro v _ more
  cases v with
  | none => rfl
  | some data =>
    rw [credentialField,List.cons_append,readCredential,read_octets]
    rfl

end TlsAuthentication.Foundations.Authority.Machine
