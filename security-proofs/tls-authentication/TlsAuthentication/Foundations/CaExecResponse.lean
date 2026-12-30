module

public import TlsAuthentication.Foundations.SignObsServer
public import TlsAuthentication.Foundations.SignServiceIndex
import all TlsAuthentication.Foundations.Service
import all TlsAuthentication.Foundations.SignServiceQuery
import all TlsAuthentication.Foundations.SignGeneralQuestion
import all TlsAuthentication.Foundations.SignObsServer
import all tls.Messages.Session
import all tls.Wire
import all tls.Wire.Presentation

/-!
# Computing one service response from the available server inputs

The slot transition chooses the directory entry by comparing public
certificate bytes. The selected grant may be an alias. Its resolved key
determines which credential is needed, even when signing fails.
-/

namespace TlsAuthentication.Foundations.Authority.Machine
open Targets Experiment Service Spec.TlsConn Spec.Tlsext
open Signatures.Order

variable {S : Type} {plan : ServicePlan S} {srv : Server S} {s mid : S}
  {id : Nat} {cred : Key → Option Bytes} {packet reply tape coins : Bytes}
  {slot : Slot} {draft : Draft} {entries : History}

attribute [local irreducible] Channel.serverExchange Service.sealRecords

@[expose] public def signature (sign : Bytes → SignatureScheme → Bytes → Bytes → Option Bytes)
    (p : PublicInput) (cred : Key → Option Bytes) (coins : Bytes)
    (m : Oracle.Move) : Option Bytes := do
  let alg ← Signatures.scheme m.tag
  let key ← Source.keyAt p m.index
  let sk ← cred key
  sign sk alg m.left coins

@[expose] public def response (plan : ServicePlan S)
    (sign : Bytes → SignatureScheme → Bytes → Bytes → Option Bytes)
    (p : PublicInput) (cred : Key → Option Bytes) (id : Nat) (tape coins : Bytes)
    (slot : Slot) (packet : Bytes) : Bytes :=
  let out := ServiceRun.advance plan p (ServiceRun.indices p) id tape slot packet
  Observed.serviceBytes plan p id tape slot packet (signature sign p cred coins out.2)

private theorem issued (send : plan.Send srv s id slot draft reply entries)
    (pub : ∀ h ∈ (plan.profile s).directory, ∃ der cert,
      (plan.profile s).publicCertificates[h.certificateIndex]? = some der ∧
      Spec.X509.decode der = some cert ∧
      Spec.Keys.publicKey cert.tbsCertificate.subjectPublicKeyInfo = some h.key)
    (fixed : ∀ g ∈ (plan.profile s).directory, cred g.key = srv.credential s g.key) :
    signature srv.sign (plan.profile s) cred (plan.signCoins s id)
      ((ServiceRun.query plan (plan.profile s) (ServiceRun.indices (plan.profile s))
        slot draft (srv.ephemeral s id)).getD idle) =
      (Observed.decode (Signatures.Order.response entries ++ [])).1 := by
  obtain ⟨_,enrolled,offer,client,selected,action⟩ := send
  have key := ServiceRun.locate_grant pub enrolled
  obtain ⟨grant,mem,same,_⟩ := enrolled
  rw [Source.keyAt_eq.mpr (handle_ok ⟨grant,mem,same⟩)] at key
  have credential := fixed grant mem
  rw [same] at credential
  obtain ⟨_,offerEq,_,_,_,_,clientEq,_,supported,legal,_⟩ := selected
  have tag := Signatures.tag_correct supported legal
  simp only [ServiceRun.query,Option.bind_eq_bind,offerEq,Option.bind_some,clientEq]
  split at action
  · rename_i failed
    rw [failed,action.2]
    rfl
  rename_i share shared ex
  rw [ex,Option.bind_some]
  split at action
  · rename_i reserved
    rw [ite_eq_left reserved,action.2]
    rfl
  rename_i ordinary
  obtain ⟨suite,neg,signed⟩ := action
  obtain ⟨_,_,_,_,hello,_,_,_,_,_,_,_,_,pick,_⟩ := neg
  have pure_eq (m : Oracle.Move) : (pure m : Option Oracle.Move) = some m := rfl
  simp only [ite_eq_right ordinary,hello,Option.bind_some,pick,pure_eq,Option.getD_some,
    signature,Option.bind_eq_bind,tag,key,credential]
  dsimp only at signed
  split at signed
  · rename_i failed
    rw [failed,signed.2]
    rfl
  rename_i out success
  rw [success,(Observed.emit_bytes signed).1,Observed.decode_success]

public theorem response_eq (step : plan.Step srv s id packet mid reply entries)
    (pub : ∀ h ∈ (plan.profile s).directory, ∃ der cert,
      (plan.profile s).publicCertificates[h.certificateIndex]? = some der ∧
      Spec.X509.decode der = some cert ∧
      Spec.Keys.publicKey cert.tbsCertificate.subjectPublicKeyInfo = some h.key)
    (fixed : ∀ g ∈ (plan.profile s).directory, cred g.key = srv.credential s g.key)
    (eph : id < plan.slots → tape = srv.ephemeral s id)
    (sig : id < plan.slots → coins = plan.signCoins s id) :
    response plan srv.sign (plan.profile s) cred id tape coins (plan.slot s id) packet = reply := by
  have actual := Observed.service_bytes step eph []
  rw [← actual]
  unfold response
  apply congrArg (Observed.serviceBytes plan (plan.profile s) id tape (plan.slot s id) packet)
  unfold ServicePlan.Step at step
  unfold ServiceRun.advance
  split at step
  · rename_i active
    rw [ite_eq_left active,eph active.1,sig active.1]
    obtain ⟨_,_,_,_,_,chosen⟩ := step
    dsimp only
    split at chosen
    · rename_i pick
      rw [pick,chosen.2.1]
      rfl
    · rename_i pick
      rw [pick,chosen.2.1]
      rfl
    · rename_i pick
      rw [pick,chosen.2.2.1]
      rfl
    · rename_i draft pick
      rw [pick]
      exact issued chosen.2 pub fixed
  rename_i off
  rw [ite_eq_right off,step.2.2]
  rfl

end TlsAuthentication.Foundations.Authority.Machine
