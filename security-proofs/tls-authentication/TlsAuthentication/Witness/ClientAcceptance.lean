module

public import TlsAuthentication.Witness.ClientRecords
import all TlsAuthentication.Witness.Flight
import all tls.Messages.Session
import all tls.Wire

/-! # One wire reply, one successful client protocol execution -/

namespace TlsAuthentication.Witness.Site.Example
open Targets Foundations Spec.TlsConn Spec.TlsClient Spec.Tlsext
attribute [local irreducible] law credential secret key Channel.serverExchange
  Direct.protectedReply Direct.session Direct.initialSession Session.serverHandshakeSecret

/-- The only protocol premise is a successful first offer build. The only
network premise is a nonempty response from the constructed server. The
ciphertext opens under the actual read secret installed in the client
trace. Certificate, CertificateVerify and Finished checks are derived. -/
public theorem accepts_wire (derive : Issuance.Derive) (ω : Tape) (hw : law.support ω)
    {client : Hello} {build : Trace} {bs : Bytes}
    (built : Runs (buildClientHello (profile (issuer derive) ω.1.1).cfg) build (client,bs) [])
    (sent : ((server (issuer derive) (Direct.responder front)).receive (initial ω.1) 0
      (Framing.handshakeRecord 0x0301 bs)).2.1 ≠ []) :
    let packet := Framing.handshakeRecord 0x0301 bs
    let slot : Service.Slot := {pending := packet}
    let out := ((server (issuer derive) (Direct.responder front)).receive (initial ω.1) 0 packet).2
    out.1.length = 616 ∧ out.2 ≠ [] ∧
    ∃ d offer hello shared steps cv clear ciphertext,
      let msg := Direct.cvMessage cv
      let before := Direct.session offer shared (Service.flight slot d hello msg msg)
      let wire := Service.flight slot d hello msg (Direct.finishMessage before)
      let read := (Direct.initialSession d offer hello shared).serverHandshakeSecret
      bs = Codec.encode d.offer ∧
      out = Direct.protectedReply slot d offer hello shared cv ∧
      out.1 = clear ++ ciphertext ∧ ClearRecords clear wire.inboundClear ∧
      ProtectedRecords read 0 ciphertext wire.encryptedFlight ∧
      Runs (handshake (profile (issuer derive) ω.1.1).cfg)
        (Direct.directTrace slot d offer hello shared cv epoch build steps []) () [] := by
  obtain ⟨len,log,d,offer,peer,share,shared,steps,cv,sel,eq,_,_,out,run⟩ :=
    accepts_reply derive ω hw built sent
  obtain ⟨_,_,ok⟩ := selected_offer sel
  rw [out] at len
  obtain ⟨ct,bytes,clear,opened⟩ :=
    Direct.opens_reply ok.shape.direct ok.shape.noRequest len
  refine ⟨?_,log,d,offer,_,shared,steps,cv,_,ct,eq,out,?_,clear,opened,run⟩
  · rw [out]; exact len
  · rw [out]; exact bytes

end TlsAuthentication.Witness.Site.Example
