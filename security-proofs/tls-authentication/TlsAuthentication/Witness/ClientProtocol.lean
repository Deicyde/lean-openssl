module

public import TlsAuthentication.Witness.ClientPath
public import TlsAuthentication.Witness.ClientFinish
public import TlsAuthentication.Witness.PublicFrontProof
import all TlsAuthentication.Witness.Flight
import all TlsAuthentication.Witness.FlightSize
import all tls.Messages.Authentication
import all tls.Messages.Session
import all tls.ClientComp
import all tls.Wire
import all tls.Wire.Presentation

/-!
# The example server and the client's protocol path

This relates one public offer, a successful mutually agreed exchange, the
actual protected server reply and the exact successful client path. The
protocol trace is distinct from the driver's memory BIO execution.
-/
namespace TlsAuthentication.Witness.Site.Example
open Targets Foundations Spec.TlsConn Spec.TlsClient Spec.Tlsext
open Spec.Tlsext.Presentation
attribute [local irreducible] key secret credential sign Channel.serverExchange
  Spec.TlsConn.verifyServerCertificate

private theorem selected_cert {derive : Issuance.Derive} {seed : Bytes} (hs : seed.length = 64)
    {slot : Service.Slot} {d : Service.Draft} {ch : ClientHello} {peer : KeyShareEntry}
    (ok : Parsed (profile (issuer derive) seed) slot d ch peer)
    (s : Session) :
    verifyServerCertificate (profile (issuer derive) seed).cfg epoch s d.certificate =
      ClientComp.pure (s.record d.certificate, d.key) := by
  obtain ⟨g,mem,der,len,loc,ky,_,cert⟩ := ok.leaf
  have eq : g = grant seed := List.mem_singleton.mp mem
  subst g
  change some (chain (issuer derive) seed).leaf = some der at loc
  cases loc
  rw [cert,ky]
  exact certificate_accepts derive seed hs s

/-- The actual secret and both wire hellos must agree at the key exchange.
The agreement hypothesis stops before EncryptedExtensions or any PKI work. -/
@[expose] public def HelloAgreement (s : Site.State) (slot : Service.Slot) (d : Service.Draft)
    (client : Hello) : Prop :=
  ∀ offer peer, Service.Selected slot d offer peer →
    ∃ share shared exchangeSteps,
      Channel.serverExchange d.group peer.key_exchange.items
        ((s.coins.val.drop 32).take (Channel.serverWidth d.group)) = some (share, shared) ∧
      let hello := front.hello slot d (s.coins.val.take 32) share
      Runs (readServerHello client hello) exchangeSteps
        (Direct.initialSession d offer hello shared) []

/-- A selected offer and a matching client/server hello exchange suffice
for a complete path of the upstream handshake program, paired with the
exact nonempty, 616-byte authenticated flight of the example responder. -/
public theorem protocol_acceptance (derive : Issuance.Derive) (s : Site.State)
    (seedLen : s.seed.length = 64) {slot : Service.Slot} {d : Service.Draft}
    (openSlot : slot.consumed = false)
    (chosen : front.select (profile (issuer derive) s.seed) slot = some d)
    (fresh : s.coins.val.take 32 ≠ helloRetryRequestRandom.toList)
    {client : Hello} {build : Trace}
    (built : Runs (buildClientHello (profile (issuer derive) s.seed).cfg)
      build (client,Codec.encode d.offer) [])
    (agreement : HelloAgreement s slot d client) :
    let out := (Direct.responder front).respond (secret s.seed) s.coins.val slot d
    out.1.length = 616 ∧ out.2 ≠ [] ∧
    ∃ offer peer share shared exchangeSteps cv,
      let hello := front.hello slot d (s.coins.val.take 32) share
      Service.Selected slot d offer peer ∧
      Channel.serverExchange d.group peer.key_exchange.items
        ((s.coins.val.drop 32).take (Channel.serverWidth d.group)) = some (share, shared) ∧
      out = Direct.protectedReply slot d offer hello shared cv ∧
      Runs (handshake (profile (issuer derive) s.seed).cfg)
        (Direct.directTrace slot d offer hello shared cv epoch build exchangeSteps []) () [] := by
  obtain ⟨offer,peer,parsed⟩ := selected_offer chosen
  obtain ⟨share,shared,exchangeSteps,success,agree⟩ := agreement offer peer parsed.chosen
  have randomLen : (s.coins.val.take 32).length = 32 := by
    rw [List.length_take,s.coins.property]; rfl
  have shareLen := Direct.share_size parsed.shape.group success
  obtain ⟨tag,neg⟩ := negotiated parsed _ _ randomLen fresh shareLen
  let hello := front.hello slot d (s.coins.val.take 32) share
  have first : Direct.ThroughCertificate (profile (issuer derive) s.seed).cfg epoch d offer
      hello shared client build exchangeSteps [] := by
    refine ⟨built, noRetry neg client, agree, ?_, ?_⟩
    · rw [parsed.ext]; rfl
    · rw [selected_cert seedLen parsed]
      exact .done
  have en := enrolled parsed
  obtain ⟨cv,eq,emitted,run⟩ :=
    Direct.accepts_response (issuer derive) front s parsed.shape en parsed.chosen success fresh
      tag neg first
  exact ⟨(Direct.respond_length (issuer derive) front s parsed.shape en parsed.chosen success
      fresh tag neg).trans (front_sizes (issuer derive) _ seedLen slot d openSlot chosen
        _ _ randomLen fresh shareLen), emitted,
    offer,peer,share,shared,exchangeSteps,cv,parsed.chosen,success,eq,run⟩

end TlsAuthentication.Witness.Site.Example
