module

public import TlsAuthentication.Foundations.Service
import all tls.Wire
import all tls.Wire.Presentation
import all tls.Messages.Session
import all tls.Messages.Validation
import all tls.ClientComp

/-! # Uniqueness of the service's final flight

The operational contract permits existentially chosen signature, Finished
and record witnesses. Their authenticated bytes are nevertheless fixed.
First determine CertificateVerify, then remove the final message from the
input to Finished, and only then compare the resulting ciphertext and log.
-/

namespace TlsAuthentication.Foundations.ReplayServer
open Targets Experiment Spec.TlsConn Spec.TlsClient Spec.Tlsext Spec.Tlsext.Presentation Service

private theorem incoming_eq {x y : Incoming} (tag : x.msg_type = y.msg_type)
    (body : x.body.items = y.body.items) (ended : x.endsRecord = y.endsRecord) : x = y := by
  have hb := Vec.ext body
  obtain ⟨⟨_, _⟩, _⟩ := x
  obtain ⟨⟨_, _⟩, _⟩ := y
  cases tag
  cases hb
  cases ended
  rfl

private theorem cv_eq {x y : CertificateVerify} (alg : x.algorithm = y.algorithm)
    (sig : x.signature.items = y.signature.items) : x = y := by
  have hs := Vec.ext sig
  cases x
  cases y
  cases alg
  cases hs
  rfl

private theorem before_last (slot : Slot) (draft : Draft) (hello sig fin fin' : Incoming) :
    (messages (flight slot draft hello sig fin)).dropLast =
      (messages (flight slot draft hello sig fin')).dropLast := by
  cases req : draft.request <;> simp only [messages, flight, req] <;> rfl

variable {S : Type} {srv : Server S} {s u : S} {slot : Slot} {d : Draft} {id : Nat}
  {offer : ClientHello} {hello : Incoming} {suite : Spec.Tls13.Suite}
  {shared coins output reply reply' : Bytes} {log log' : History}

/-- Compare actual emitted flights, even if the server states differ. -/
public theorem emit_unique
    (h : Emit srv s id slot d offer hello suite shared coins output reply log)
    (k : Emit srv u id slot d offer hello suite shared coins output reply' log') :
    reply = reply' ∧ log = log' := by
  obtain ⟨cv, sig, fin, raw, v, ends, _, _, out, _, alg, enc, _, _, mac, _, sealed, rfl, rfl⟩ := h
  obtain ⟨cv', sig', fin', raw', v', ends', _, _, out', _, alg', enc', _, _, mac', _, sealed',
    rfl, rfl⟩ := k
  have same : cv = cv' := cv_eq (alg.trans alg'.symm) (out.trans out'.symm)
  subst cv'
  obtain ⟨_, _, _, _, _, _, st, ft, edge⟩ := v
  obtain ⟨_, _, _, _, _, _, st', ft', edge'⟩ := v'
  have signature : sig = sig' := incoming_eq (st.trans st'.symm) (enc.symm.trans enc')
    ((ends sig (by simp [flight])).trans (ends' sig' (by simp [flight])).symm)
  subst sig'
  have finished : fin = fin' := by
    apply incoming_eq (ft.trans ft'.symm) _ (edge.trans edge'.symm)
    change fin.body.items = fin'.body.items
    rw [mac, mac', before_last slot d hello sig fin fin']
    rfl
  subst fin'
  have ciphertext := Option.some.inj (sealed.symm.trans sealed')
  subst raw'
  exact ⟨rfl, rfl⟩

end TlsAuthentication.Foundations.ReplayServer
