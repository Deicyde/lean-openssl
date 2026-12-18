module

public import TlsAuthentication.Witness.DriverOffer
import all TlsAuthentication.Witness.DriverOffer
import all TlsAuthentication.Witness.ClientOffer
import all TlsAuthentication.Witness.ClientProtocol
import all TlsAuthentication.Witness.ClientReply
import all TlsAuthentication.Witness.Flight
import all TlsAuthentication.Witness.PublicFrontProof
import all tls.Messages.Authentication
import all tls.Messages.HelloChecks
import all tls.Messages.Session
import all tls.ClientComp
import all tls.Wire
import all tls.Wire.Presentation

/-!
# The exact trace consumed by the TLS driver

The X25519 and Ed25519 paths require no further draws. Keep the
per-message record boundaries, lengths and scheme alongside the trace.
-/

namespace TlsAuthentication.Witness.Site
open Targets Foundations Experiment Spec.TlsConn Spec.TlsClient Spec.Tlsext
open Spec.Tlsext.Presentation

namespace Direct
attribute [local irreducible] sign credential secret Service.signingInput Channel.serverExchange

/-- Retain the scheme and width of the actual signing result. -/
private theorem signed_response (issue : Issuer) (f : Front) (s : Site.State)
    {slot : Service.Slot} {d : Service.Draft} {offer : ClientHello} {peer : KeyShareEntry}
    {share shared : Bytes}
    (shape : Shape slot d) (en : Service.Enrolled (profile issue s.seed) d)
    (parsed : Service.Selected slot d offer peer)
    (success : Channel.serverExchange d.group peer.key_exchange.items
      ((s.coins.val.drop 32).take (Channel.serverWidth d.group)) = some (share, shared))
    (fresh : s.coins.val.take 32 ≠ helloRetryRequestRandom.toList)
    (tag : (f.hello slot d (s.coins.val.take 32) share).msg_type = HandshakeType.server_hello)
    (ok : Service.Negotiated slot offer d.group (s.coins.val.take 32) share
      (f.hello slot d (s.coins.val.take 32) share) suite)
    {client : Hello} {build exchangeSteps certSteps : Trace}
    (prefixRun : ThroughCertificate (profile issue s.seed).cfg epoch d offer
      (f.hello slot d (s.coins.val.take 32) share) shared client build exchangeSteps certSteps) :
    let hello := f.hello slot d (s.coins.val.take 32) share
    let out := (responder f).respond (secret s.seed) s.coins.val slot d
    ∃ cv, out = protectedReply slot d offer hello shared cv ∧ out.2 ≠ [] ∧
      Runs (handshake (profile issue s.seed).cfg)
        (directTrace slot d offer hello shared cv epoch build exchangeSteps certSteps) () [] ∧
      cv.algorithm = SignatureScheme.ed25519 ∧ cv.signature.items.length = 64 := by
  obtain ⟨sig, signed, _, emitted⟩ := responds issue f s shape en parsed success fresh tag ok
  simp only [server] at signed
  obtain ⟨sk, cred, hs⟩ := Option.bind_eq_some_iff.mp signed
  have hk := credential_publicKey cred
  have len := (sign_valid hk hs).1
  let cv : CertificateVerify :=
    ⟨d.algorithm, opaqueOf sig ⟨Nat.zero_le _, by omega⟩⟩
  obtain ⟨_, read, _, _, _, _, found, offered, _⟩ := parsed
  refine ⟨cv, ?_, emitted, ?_, shape.algorithm, len⟩
  · simp only [responder, respond, read, found, success, fresh, ↓reduceIte, complete, signed,
      dite_eq_left len]
    rfl
  · exact accepts_handshake slot d offer _ shared cv shape tag hk hs
      (List.contains_iff_mem.mpr offered) _ _ _ _ _ _ prefixRun.built prefixRun.noRetry
      prefixRun.negotiated (empty_extensions _ _ prefixRun.empty) prefixRun.certified

end Direct

namespace Example
attribute [local irreducible] law key secret credential sign Channel.serverExchange
  Spec.TlsConn.verifyServerCertificate

private theorem chosen_of_sent (derive : Issuance.Derive) (ω : Tape) (bs : Bytes)
    (sent : ((server (issuer derive) (Direct.responder front)).receive (initial ω.1) 0
      (Framing.handshakeRecord 0x0301 bs)).2.1 ≠ []) :
    ∃ d, front.select (profile (issuer derive) ω.1.1)
      {pending := Framing.handshakeRecord 0x0301 bs} = some d ∧ bs = Codec.encode d.offer := by
  let slot : Service.Slot := {pending := Framing.handshakeRecord 0x0301 bs}
  cases sel : front.select (profile (issuer derive) ω.1.1) slot with
  | none =>
    change (Site.receive _ _ _ _ _).2.1 ≠ [] at sent
    rw [Site.receive,ite_eq_left ⟨rfl,rfl⟩] at sent
    let s := initial ω.1
    change (match front.select (profile (issuer derive) ω.1.1) slot with
      | none => ({s with slot}, ([] : Bytes), ([] : History))
      | some d => ({s with slot := {consumed := true}},
        (Direct.responder front).respond (secret s.seed) s.coins.val slot d)).2.1 ≠ [] at sent
    rw [sel] at sent
    exact False.elim (sent rfl)
  | some d =>
    have drop : slot.pending.drop 5 = bs := by rfl
    exact ⟨d,rfl,drop.symm.trans (body_of_selection sel)⟩

/-- The actual reply has a trace with no actions inside ServerHello
or certificate verification. All sizes are for this very same reply. -/
public theorem driver_trace (derive : Issuance.Derive) (ω : Tape) (hw : law.support ω)
    (fresh : ¬ Reserved ω)
    {client : Hello} {build : Trace} {bs : Bytes}
    (built : Runs (buildClientHello (profile (issuer derive) ω.1.1).cfg) build (client,bs) [])
    (sent : ((server (issuer derive) (Direct.responder front)).receive (initial ω.1) 0
      (Framing.handshakeRecord 0x0301 bs)).2.1 ≠ []) :
    let packet := Framing.handshakeRecord 0x0301 bs
    let slot : Service.Slot := {pending := packet}
    let out := ((server (issuer derive) (Direct.responder front)).receive (initial ω.1) 0 packet).2
    out.1.length = 616 ∧ out.2 ≠ [] ∧
    ∃ d offer peer share shared cv,
      let hello := front.hello slot d (ω.1.2.take 32) share
      front.select (profile (issuer derive) ω.1.1) slot = some d ∧
      bs = Codec.encode d.offer ∧ Parsed (profile (issuer derive) ω.1.1) slot d offer peer ∧
      Channel.serverExchange d.group peer.key_exchange.items
        ((ω.1.2.drop 32).take (Channel.serverWidth d.group)) = some (share, shared) ∧
      out = Direct.protectedReply slot d offer hello shared cv ∧
      Runs (handshake (profile (issuer derive) ω.1.1).cfg)
        (Direct.directTrace slot d offer hello shared cv epoch build [] []) () [] ∧
      cv.algorithm = SignatureScheme.ed25519 ∧ cv.signature.items.length = 64 ∧
      Service.Negotiated slot offer d.group (ω.1.2.take 32) share hello Direct.suite ∧
      hello.msg_type = HandshakeType.server_hello ∧ hello.endsRecord = true ∧
      hello.body.items.length = 118 ∧ d.extensions.body.items.length = 2 ∧
      d.certificate.body.items.length = 283 := by
  let slot : Service.Slot := {pending := Framing.handshakeRecord 0x0301 bs}
  let s := initial ω.1
  have seedLen : s.seed.length = 64 := ((support ω).mp hw).1.1
  obtain ⟨d,sel,eq⟩ := chosen_of_sent derive ω bs sent
  have response := receive_selected derive ω sel
  rw [response] at sent
  obtain ⟨offer,peer,ok⟩ := selected_offer sel
  have success := (emitted_checks (s := s) ok.chosen sent).2
  obtain ⟨⟨share,shared⟩,ex⟩ := Option.ne_none_iff_exists'.mp success
  have hr : (s.coins.val.take 32).length = 32 := by
    rw [List.length_take,s.coins.property]; rfl
  have ordinary : s.coins.val.take 32 ≠ helloRetryRequestRandom.toList := by
    rw [show s.coins.val = ω.1.2 from initial_coins ω hw]; exact fresh
  have size := Direct.share_size ok.shape.group ex
  obtain ⟨tag,neg⟩ := negotiated ok _ _ hr ordinary size
  have built' := built
  rw [eq] at built'
  obtain ⟨first,direct,a,keys,pub⟩ := build_binding
    (root := (chain (issuer derive) s.seed).root) built' ok.chosen
  have found := ok.chosen.2.2.2.2.2.2.1
  rw [ok.shape.group] at found
  have hg := List.find?_some (p := fun e : KeyShareEntry => e.group == NamedGroup.x25519) found
  have lookup : client.keys.find? (fun k => k.1.group == NamedGroup.x25519) =
      some (peer, .x25519 a) := by
    simp only [keys, List.find?, hg]
  let hello := front.hello slot d (s.coins.val.take 32) share
  have through : Direct.ThroughCertificate (profile (issuer derive) s.seed).cfg epoch d offer
      hello shared client build [] [] := by
    refine ⟨built', noRetry neg client, ?_, ?_, ?_⟩
    · unfold hello
      rw [server_hello_ok ok first direct lookup pub hr ordinary ex]
      exact .done
    · rw [ok.ext]; rfl
    · rw [selected_cert seedLen ok]
      exact .done
  have en := enrolled ok
  obtain ⟨cv,out,log,run,alg,sigLen⟩ :=
    Direct.signed_response (issuer derive) front s ok.shape en ok.chosen ex ordinary tag neg through
  have width := (Direct.respond_length (issuer derive) front s ok.shape en ok.chosen ex
    ordinary tag neg).trans (front_sizes (issuer derive) _ seedLen slot d rfl sel _ _ hr ordinary size)
  have helloLen : hello.body.items.length = 118 := by
    unfold hello
    rw [hello_format ok.chosen.2.1 ok.sid hr size]
    exact body_length _ _ _ hr ok.sid size
  have extLen : d.extensions.body.items.length = 2 := by rw [ok.ext]; rfl
  have certLen : d.certificate.body.items.length = 283 := by
    obtain ⟨_,_,der,len,_,_,_,cert⟩ := ok.leaf
    rw [cert]
    simp only [certMessage,opaqueOf,List.length_append,List.length_cons,List.length_nil,len]
  dsimp only
  rw [response,← initial_coins ω hw]
  exact ⟨width,log,d,offer,peer,share,shared,cv,sel,eq,ok,ex,out,run,
    alg,sigLen,neg,tag,neg.2.1,helloLen,extLen,certLen⟩

end Example
end TlsAuthentication.Witness.Site
