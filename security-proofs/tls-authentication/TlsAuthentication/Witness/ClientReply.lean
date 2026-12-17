module

public import TlsAuthentication.Witness.ClientOffer
import all TlsAuthentication.Foundations.Framing
import all TlsAuthentication.Witness.Flight
import all tls.Wire.Presentation
import all tls.Wire.PresentationTheorems
import all tls.Wire
import all tls.Records.Output
import all tls.Messages.HelloChecks

/-!
# From an original single-record ClientHello to a successful protocol trace

This result starts with bytes produced by the upstream builder. The caller
does not supply a selected draft, a key agreement, or a successful client
trace. The actual server can decline to reply, so nonempty output is explicit.
-/

namespace TlsAuthentication.Witness.Site.Example
open Targets Foundations Spec.TlsConn Spec.TlsClient Spec.Tlsext
open Spec.Tlsext.Presentation
attribute [local irreducible] law credential secret key Channel.serverExchange

/-- The selected message is the complete payload of the input record. -/
private theorem body_of_selection {p : PublicInput} {slot : Service.Slot} {d : Service.Draft}
    (h : front.select p slot = some d) :
    slot.pending.drop 5 = Codec.encode d.offer := by
  simp only [front, selectOffer] at h
  cases hr : slot.retry with
  | some retry => simp [hr] at h
  | none =>
    simp only [hr,Option.isSome_none,Bool.false_eq_true,↓reduceIte,Option.bind_eq_bind,
      Option.bind_eq_some_iff] at h
    obtain ⟨m,_,_,_,_,_,_,_,h⟩ := h
    split at h
    · split at h
      · rename_i yes
        cases h
        rw [yes.1, Direct.encoded]
        rfl
      · contradiction
    · contradiction

/-- For any supported tape, a nonempty reply by the actual server to the
builder's first record is exactly the protected flight for a successful
execution of Axiom's handshake program. This is a statement about the
protocol trace. Realizing the trace via the BIO driver is a separate step. -/
public theorem accepts_reply (derive : Issuance.Derive) (ω : Tape) (hw : law.support ω)
    {client : Hello} {build : Trace} {bs : Bytes}
    (built : Runs (buildClientHello (profile (issuer derive) ω.1.1).cfg) build (client,bs) [])
    (sent : ((server (issuer derive) (Direct.responder front)).receive (initial ω.1) 0
      (Framing.handshakeRecord 0x0301 bs)).2.1 ≠ []) :
    let packet := Framing.handshakeRecord 0x0301 bs
    let slot : Service.Slot := {pending := packet}
    let out := ((server (issuer derive) (Direct.responder front)).receive (initial ω.1) 0 packet).2
    out.1.length = 616 ∧ out.2 ≠ [] ∧
    ∃ d offer peer share shared exchangeSteps cv,
      let hello := front.hello slot d (ω.1.2.take 32) share
      front.select (profile (issuer derive) ω.1.1) slot = some d ∧
      bs = Codec.encode d.offer ∧ Service.Selected slot d offer peer ∧
      Channel.serverExchange d.group peer.key_exchange.items
        ((ω.1.2.drop 32).take (Channel.serverWidth d.group)) = some (share, shared) ∧
      out = Direct.protectedReply slot d offer hello shared cv ∧
      Runs (handshake (profile (issuer derive) ω.1.1).cfg)
        (Direct.directTrace slot d offer hello shared cv epoch build exchangeSteps []) () [] := by
  let slot : Service.Slot := {pending := Framing.handshakeRecord 0x0301 bs}
  let s := initial ω.1
  let p := profile (issuer derive) ω.1.1
  let srv := server (issuer derive) (Direct.responder front)
  have response : (srv.receive s 0 slot.pending).2 =
      match front.select p slot with
      | none => ([],[])
      | some d => (Direct.responder front).respond (secret s.seed) s.coins.val slot d := by
    change (Site.receive _ _ _ _ _).2 = _
    rw [Site.receive,ite_eq_left ⟨rfl,rfl⟩]
    change (match front.select p slot with
      | none => ({s with slot}, ([] : Bytes), ([] : History))
      | some d => ({s with slot := {consumed := true}},
        (Direct.responder front).respond (secret s.seed) s.coins.val slot d)).2 = _
    cases front.select p slot <;> rfl
  change (srv.receive s 0 slot.pending).2.1 ≠ [] at sent
  cases sel : front.select p slot with
  | none => rw [response,sel] at sent; exact False.elim (sent rfl)
  | some d =>
    rw [sel] at response
    rw [response] at sent
    have body : bs = Codec.encode d.offer := by
      have drop : slot.pending.drop 5 = bs := by rfl
      exact drop.symm.trans (body_of_selection sel)
    rw [body] at built
    obtain ⟨len,log,ch,peer,share,shared,steps,cv,chosen,ex,eq,ok⟩ :=
      accepts_emitted derive s ((support ω).mp hw).1.1 rfl sel built sent
    dsimp only
    rw [response]
    refine ⟨len,log,d,ch,peer,share,shared,steps,cv,sel,body,chosen,?_,?_,?_⟩
    all_goals rw [← initial_coins ω hw]
    · exact ex
    · exact eq
    · exact ok

end TlsAuthentication.Witness.Site.Example
