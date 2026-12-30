module

public import TlsAuthentication.Foundations.DrawDemand
import all PublicKey
import all EcParameters
import all PrimeCurves
import all IntegerEncoding
import all tls.Messages.Validation
import all tls.Random

/-! # The request lengths allowed by the client's signature checks

The certificate policy checks the order of the issuer's curve. Its
blinding routine uses the field modulus, with an extra bit for some
moduli. Relate these distinct quantities by checking the finite table
used for both object identifiers and explicit parameters.
-/

namespace TlsAuthentication.Targets.Recorder.DrawSource
open Spec.TlsConn Spec.Ecdsa Spec.Keys Spec.TlsClient

@[expose] public def widths : RandomSource → List Nat
  | .publicDrbg => [16,32]
  | .privateDrbg => [28,30,32,40,48,49,64,66]

@[expose] public def blindBytes (p : Nat) : Nat :=
  let n := Spec.Modarith.bits p
  let long := !p.testBit (n - 2) && !p.testBit (n - 3)
  ((if long then n + 1 else n) + 7) / 8

private theorem lookup_mem {α β : Type} [BEq α] {xs : List (α × β)}
    {k : α} {v : β} (h : xs.lookup k = some v) : v ∈ xs.map Prod.snd := by
  induction xs with
  | nil => cases h
  | cons x xs ih =>
    rw [List.lookup_cons] at h
    split at h
    · cases h; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih h)

private theorem named {params : Option Spec.X509.OpenValue} {c : Curve}
    (ec : primeCurve? params = some c) : c ∈ namedCurves.map Prod.snd := by
  unfold primeCurve? curve? at ec
  split at ec
  · split at ec
    · exact lookup_mem ec
    · contradiction
  · obtain ⟨s,_,specified⟩ := Option.bind_eq_some_iff.mp ec
    split at specified
    · exact List.mem_of_find?_eq_some specified
    · contradiction
  · contradiction

private theorem decoded {spki : Spec.X509.SubjectPublicKeyInfo} {c : Curve} {pt : Point c}
    (ec : publicKey spki = some (.ec c pt)) : c ∈ namedCurves.map Prod.snd := by
  unfold publicKey at ec
  split at ec
  · contradiction
  dsimp only at ec
  split at ec
  all_goals try unfold rsaPublicKey at ec
  all_goals try unfold rsaPssPublicKey at ec
  all_goals repeat' split at ec
  all_goals try simp [Option.map_eq_some_iff] at ec
  unfold ecPublicKey at ec
  split at ec
  · simp [Option.map_eq_some_iff] at ec
  split at ec
  · rename_i curve found
    obtain ⟨_,_,key⟩ := Option.map_eq_some_iff.mp ec
    cases key
    exact named found
  · simp [Option.map_eq_some_iff] at ec
  · contradiction

set_option maxRecDepth 10000
set_option maxHeartbeats 2000000 in
private theorem strong_table :
    (namedCurves.map Prod.snd).all (fun c => decide (224 ≤ Spec.Modarith.bits c.n →
      blindBytes c.p ∈ widths .privateDrbg)) = true := by decide

public theorem issuer_width {spki : Spec.X509.SubjectPublicKeyInfo} {c : Curve} {pt : Point c}
    (strong : 224 ≤ Spec.Modarith.bits c.n) (ec : publicKey spki = some (.ec c pt)) :
    blindBytes c.p ∈ widths .privateDrbg := by
  exact of_decide_eq_true (List.all_eq_true.mp strong_table _ (decoded ec))
    strong

private theorem offered_table :
    (ecdsaSchemes.map Prod.snd).all (fun x => (widths .privateDrbg).contains
      (blindBytes x.1.p)) = true := by decide

public theorem signature_width {scheme : Spec.Tlsext.SignatureScheme} {c : Curve}
    {digest : Spec.Sha2.Variant} (h : ecdsaSchemes.lookup scheme = some (c,digest)) :
    blindBytes c.p ∈ widths .privateDrbg :=
  List.contains_iff_mem.mp (List.all_eq_true.mp offered_table _ (lookup_mem h))

end TlsAuthentication.Targets.Recorder.DrawSource
