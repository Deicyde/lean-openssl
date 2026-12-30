module

public import TlsAuthentication.Foundations.CaBinReduction
public import TlsAuthentication.Foundations.SignOnlineQuery
import all TlsAuthentication.Foundations.CaExecInputRows
import all TlsAuthentication.Foundations.CaExecResponse
import all TlsAuthentication.Foundations.Service
import all TlsAuthentication.Foundations.SignServiceQuery
import all TlsAuthentication.Foundations.Signatures
import all TlsAuthentication.Foundations.AlignDigest
import all tls.Messages.Validation
import all tls.Messages.Session
import all tls.KeySchedule
import all tls.Wire

/-! # Using the supplied signing circuit during authority replay

Read the output as the same presence flag and length-prefixed bytes
used for credentials. The server can sign only a formatted message
with a supported algorithm, a live key and a full slot of coins.
-/

namespace TlsAuthentication.Foundations.Authority.Machine
open Targets Composition Experiment Circuit Spec.TlsConn Spec.Tlsext Signatures.Order
open Service (Slot Draft)
variable {Ω S : Type} {d : Deployment Ω S} {plan : ServicePlan S} {en : Enrollment Ω}
  {q : Resources} {u : Ω} {a : d.Attacker} {z : Advice d} {width id : Nat}
  {sign : Signer} {cred : Key → Option Bytes} {p : PublicInput} {c : Cost.Code}
  {tape coins packet : Bytes} {slot : Slot} {m : Oracle.Move}

attribute [local irreducible] Channel.serverExchange

@[expose] public def signer (c : Cost.Code) : Signer := fun sk alg msg coins =>
  let input := octets sk ++ natBits alg.toNat ++ octets msg ++ octets coins
  ((readCredential (c.eval input)).map Prod.fst).join

private theorem credential_roundtrip (value : Option Bytes) :
    readCredential (credentialField value) = some (value,[]) := by
  cases value with
  | none => rfl
  | some v =>
    have h := ServiceRun.read_octets v []
    rw [List.append_nil] at h
    rw [credentialField,readCredential,h]
    rfl

@[expose] public def Implements (c : Cost.Code) (sign : Signer)
    (cred : Key → Option Bytes) (width : Nat) :=
  ∀ k sk, cred k = some sk → ∀ i alg, Signatures.scheme i = some alg →
    ∀ msg coins : Bytes, msg.length ≤ 146 → coins.length = width →
      signer c sk alg msg coins = sign sk alg msg coins

public theorem signer_exists (cost : Adequate d plan en q) :
    ∃ c : Cost.Code, c.size ≤ q.endpoint ∧ ∀ u, d.law.support u →
      Implements c d.server.sign (d.server.credential (d.initial u)) en.signWidth := by
  obtain ⟨code,paid,eq⟩ := cost.size.signing
  refine ⟨code,paid,?_⟩
  intro u hu k sk present i alg scheme msg coins len sized
  have correct := eq u hu k sk present i alg scheme msg coins (Nat.le_trans len (by decide +kernel)) sized
  change code.eval _ = credentialField (d.server.sign sk alg msg coins) at correct
  unfold signer
  dsimp only
  rw [correct,credential_roundtrip]
  rfl

private theorem query_compact {draft : Draft} {indices : List Nat}
    (h : ServiceRun.query plan p indices slot draft tape = some m) :
    m.left.length ≤ 146 := by
  unfold ServiceRun.query at h
  obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨_,_⟩,_,h⟩ := Option.bind_eq_some_iff.mp h
  dsimp only at h
  split at h
  · contradiction
  obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨suite,hs,h⟩ := Option.bind_eq_some_iff.mp h
  cases h
  apply (show ∀ bs, (Spec.TlsClient.signedContent (Spec.Tls13.transcriptHash suite bs)).length ≤ 146 from
    fun bs => by have := (Online.format_signed (Origins.selected_digest hs) bs).length; omega)

public theorem Implements.signature_eq (h : Implements c sign cred width)
    (small : m.left.length ≤ 146) (len : coins.length = width) :
    signature (signer c) p cred coins m = signature sign p cred coins m := by
  unfold signature
  cases scheme : Signatures.scheme m.tag with
  | none => rfl
  | some alg =>
    cases key : Source.keyAt p m.index with
    | none => rfl
    | some k =>
      cases present : cred k with
      | none => simp [Bind.bind,Option.bind,present]
      | some sk => simp [Bind.bind,Option.bind,present,h k sk present m.tag alg scheme _ _ small len]

public theorem Implements.response_eq (h : Implements c sign cred width)
    (size : id < plan.slots → coins.length = width) :
    response plan (signer c) p cred id tape coins slot packet =
      response plan sign p cred id tape coins slot packet := by
  unfold response
  apply congrArg (Observed.serviceBytes plan p id tape slot packet)
  unfold ServiceRun.advance
  split
  · rename_i live
    dsimp only
    split
    · rfl
    · rfl
    · rfl
    · rename_i draft _
      cases hh : ServiceRun.query _ _ _ _ _ _ with
      | none => rfl
      | some m => exact h.signature_eq (query_compact hh) (size live.1)
  rfl

end TlsAuthentication.Foundations.Authority.Machine
