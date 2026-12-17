module

public import TlsAuthentication.Witness.ClientProtocol
public import TlsAuthentication.Witness.ClientHelloRead
public import tls.WireTheorems
import all TlsAuthentication.Foundations.Framing
import all tls.Messages.ClientHello
import all tls.Messages.HelloChecks
import all tls.Wire
import all tls.Wire.Presentation
import all tls.Wire.PresentationTheorems
import all tls.ClientComp

/-!
# Binding the client's private X25519 key to the selected public share

Recover the exact single share from the initial ClientHello builder, its
wire encoding and the public server selector. No key uniqueness assumption
or claim of handshake acceptance enters this argument.
-/
namespace TlsAuthentication.Witness.Site.Example
open Targets Foundations Spec.TlsConn Spec.TlsClient Spec.Tlsext
open Spec.Tlsext.Presentation

private theorem ext_eq {t : ExtensionType} {bs : Bytes} {e : Extension}
    (ok : extension t bs = some e) : e.extension_type = t ∧ e.extension_data.items = bs := by
  obtain ⟨v, made, rfl⟩ := Option.map_eq_some_iff.mp ok
  exact ⟨rfl,Framing.items_of made⟩

local instance : LawfulCodec KeyShareEntry :=
  LawfulCodec.ofFields (β := KeyShareEntry)
    (fun e => (e.group, e.key_exchange)) (fun p => ⟨p.1, p.2⟩)
    (fun _ => rfl) (fun _ => rfl)

local instance : LawfulCodec KeyShareClientHello :=
  LawfulCodec.ofFields (β := KeyShareClientHello) (·.client_shares) (⟨·⟩)
    (fun _ => rfl) (fun _ => rfl)

private theorem share_recovered {ch : ClientHello} {e : KeyShareClientHello}
    (h : extensionData ch.extensionList ExtensionType.key_share = some (Codec.encode e)) :
    offeredShares ch = e.client_shares.items := by
  rw [offeredShares,h]
  simp only [Option.bind_some, (LawfulCodec.decodeExact_eq_some_iff _ e).mpr rfl,
    Option.map_some,Option.getD_some]

private theorem offer_decoded {cfg : Config} {random : Random} {sid : Bytes}
    {shares : List KeyShareEntry} {ch : ClientHello} {bs : Bytes}
    (h : makeOffer cfg random sid shares none = some (ch,bs)) :
    clientHelloMessage bs = some ch ∧ offeredShares ch = shares := by
  unfold makeOffer at h
  obtain ⟨groups,_,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨schemes,_,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨versions,_,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨entries,hk,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨host,_,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨names,_,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨cookie,hcookie,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨tls12,h12,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨g,eg,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨s,es,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨v,ev,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨p,ep,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨k,ek,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨n,_,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨session,_,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨suites,_,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨compression,_,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨ext,he,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨bytes,hb,h⟩ := Option.bind_eq_some_iff.mp h
  cases h
  constructor
  · obtain ⟨body,hm,eq⟩ := Option.map_eq_some_iff.mp hb
    exact (clientHelloMessage_eq_some_iff _ _).mpr
      ⟨⟨HandshakeType.client_hello,body⟩,rfl,Framing.items_of hm,eq⟩
  · have skip (x : Extension) (xs : List Extension)
        (hx : x.extension_type ≠ ExtensionType.key_share) :
        extensionData (x :: xs) ExtensionType.key_share = extensionData xs ExtensionType.key_share := by
      simp [extensionData, List.find?, beq_eq_false_iff_ne.mpr hx]
    have old (xs : List Extension) :
        extensionData (tls12 ++ xs) ExtensionType.key_share = extensionData xs ExtensionType.key_share := by
      have eq := congrArg (fun o : Option (List Extension) => o.getD []) h12
      change _ = tls12 at eq
      rw [← eq]
      rfl
    have hit (xs : List Extension) :
        extensionData (k :: xs) ExtensionType.key_share = some k.extension_data.items := by
      simp [extensionData,List.find?,(ext_eq ek).1]
    refine Eq.trans (share_recovered (e := ⟨entries⟩) ?_) (Framing.items_of hk)
    cases hcookie
    simp only [ClientHello.extensionList, Option.map_some, Option.getD_some, Framing.items_of he,
      List.append_assoc, List.cons_append, List.nil_append]
    rw [skip g _ (by rw [(ext_eq eg).1]; decide +kernel), old,
      skip s _ (by rw [(ext_eq es).1]; decide +kernel),
      skip v _ (by rw [(ext_eq ev).1]; decide +kernel),
      skip p _ (by rw [(ext_eq ep).1]; decide +kernel), hit, (ext_eq ek).2]

private theorem one_entry {xs ys : Trace} {keys : List (KeyShareEntry × PrivateKey)}
    (h : Runs (List.mapM.loop keyShare [NamedGroup.x25519] []) xs keys ys) :
    ∃ peer a, keys = [(peer,.x25519 a)] ∧ peer.key_exchange.items = (Spec.X25519.publicKey a).toList := by
  obtain ⟨x,_,hx,tail⟩ := Runs.bind_iff.mp h
  unfold keyShare at hx
  simp only [show (NamedGroup.x25519 == NamedGroup.X25519MLKEM768) = false by decide +kernel,
    Bool.false_eq_true,beq_self_eq_true,↓reduceIte] at hx
  obtain ⟨_,_,_,hx⟩ := Runs.bind_iff.mp hx
  obtain ⟨a,_,_,hx⟩ := Runs.bind_iff.mp hx
  obtain ⟨entry,_,made,hx⟩ := Runs.bind_iff.mp hx
  obtain ⟨rfl,_⟩ := Runs.pure_iff.mp hx
  obtain ⟨rfl,_⟩ := Runs.pure_iff.mp tail
  exact ⟨_,a,rfl,Framing.items_of (Framing.succeeds made)⟩

public theorem build_binding {root : Bytes} {client : Hello} {build : Trace}
    {slot : Service.Slot} {d : Service.Draft} {ch : ClientHello} {peer : KeyShareEntry}
    (built : Runs (buildClientHello (config root)) build (client,Codec.encode d.offer) [])
    (selected : Service.Selected slot d ch peer) :
    client.first = ch ∧ client.retry = none ∧
    ∃ a, client.keys = [(peer,.x25519 a)] ∧ peer.key_exchange.items = (Spec.X25519.publicKey a).toList := by
  unfold buildClientHello at built
  obtain ⟨_,_,_,built⟩ := Runs.bind_iff.mp built
  obtain ⟨_,_,_,built⟩ := Runs.bind_iff.mp built
  obtain ⟨keys,_,hs,built⟩ := Runs.bind_iff.mp built
  obtain ⟨_,_,_,built⟩ := Runs.bind_iff.mp built
  obtain ⟨⟨offer,bs⟩,_,ok,built⟩ := Runs.bind_iff.mp built
  obtain ⟨equal,_⟩ := Runs.pure_iff.mp built
  obtain ⟨read,entries⟩ := offer_decoded (Framing.succeeds ok)
  obtain ⟨entry,a,rfl,keyEq⟩ := one_entry hs
  obtain ⟨_,same,_,_,_,_,found,_⟩ := selected
  have beq : bs = Codec.encode d.offer := congrArg Prod.snd equal
  have ceq : (⟨offer,none,[(entry,.x25519 a)]⟩ : Hello) = client := congrArg Prod.fst equal
  rw [beq, Direct.encoded,same] at read
  cases Option.some.inj read
  rw [entries] at found
  have hit : peer = entry := List.mem_singleton.mp (List.mem_of_find?_eq_some found)
  rw [← ceq]
  subst peer
  exact ⟨rfl,rfl,a,rfl,keyEq⟩

/-- Once the server exchange returns a shared key, its agreement with
the client follows from Axiom's builder and the bytes seen by the selector. -/
public theorem hello_agreement (derive : Issuance.Derive) (s : Site.State)
    {slot : Service.Slot} {d : Service.Draft}
    (chosen : front.select (profile (issuer derive) s.seed) slot = some d)
    (fresh : s.coins.val.take 32 ≠ helloRetryRequestRandom.toList)
    {client : Hello} {build : Trace}
    (built : Runs (buildClientHello (profile (issuer derive) s.seed).cfg)
      build (client,Codec.encode d.offer) [])
    (success : ∀ offer peer, Service.Selected slot d offer peer →
      Channel.serverExchange d.group peer.key_exchange.items
        ((s.coins.val.drop 32).take (Channel.serverWidth d.group)) ≠ none) :
    HelloAgreement s slot d client := by
  obtain ⟨ch,peer,ok⟩ := selected_offer chosen
  intro x y sel
  have same := Option.some.inj (sel.2.1.symm.trans ok.chosen.2.1)
  subst x
  have found := ok.chosen.2.2.2.2.2.2.1
  have eq := Option.some.inj (sel.2.2.2.2.2.2.1.symm.trans found)
  subst y
  obtain ⟨first,direct,a,keys,pub⟩ := build_binding
    (root := (chain (issuer derive) s.seed).root) built ok.chosen
  rw [ok.shape.group] at found
  have hg := List.find?_some (p := fun e : KeyShareEntry => e.group == NamedGroup.x25519) found
  have lookup : client.keys.find? (fun k => k.1.group == NamedGroup.x25519) =
      some (peer, .x25519 a) := by
    simp only [keys, List.find?, hg]
  obtain ⟨⟨share,shared⟩,ex⟩ := Option.ne_none_iff_exists'.mp (success ch peer ok.chosen)
  have hr : (s.coins.val.take 32).length = 32 := by
    rw [List.length_take,s.coins.property]; rfl
  refine ⟨share,shared,[],ex,?_⟩
  dsimp only
  rw [server_hello_ok ok first direct lookup pub hr fresh ex]
  exact .done

/-- Protocol acceptance with key agreement discharged. The only
exchange condition concerns the *server's* contribution. -/
public theorem protocol_of_build (derive : Issuance.Derive) (s : Site.State)
    (seedLen : s.seed.length = 64) {slot : Service.Slot} {d : Service.Draft}
    (openSlot : slot.consumed = false)
    (chosen : front.select (profile (issuer derive) s.seed) slot = some d)
    (fresh : s.coins.val.take 32 ≠ helloRetryRequestRandom.toList)
    {client : Hello} {build : Trace}
    (built : Runs (buildClientHello (profile (issuer derive) s.seed).cfg)
      build (client,Codec.encode d.offer) [])
    (success : ∀ offer peer, Service.Selected slot d offer peer →
      Channel.serverExchange d.group peer.key_exchange.items
        ((s.coins.val.drop 32).take (Channel.serverWidth d.group)) ≠ none) :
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
  exact protocol_acceptance derive s seedLen openSlot chosen fresh built
    (hello_agreement derive s chosen fresh built success)

/-- The server can only send a nonempty flight after both checks. -/
private theorem emitted_checks {s : Site.State} {slot : Service.Slot}
    {d : Service.Draft} {ch : ClientHello} {peer : KeyShareEntry}
    (selected : Service.Selected slot d ch peer)
    (sent : ((Direct.responder front).respond (secret s.seed) s.coins.val slot d).1 ≠ []) :
    s.coins.val.take 32 ≠ helloRetryRequestRandom.toList ∧
    Channel.serverExchange d.group peer.key_exchange.items
      ((s.coins.val.drop 32).take (Channel.serverWidth d.group)) ≠ none := by
  obtain ⟨_,read,_,_,_,_,found,_⟩ := selected
  simp only [Direct.responder, Direct.respond, read, found] at sent
  split at sent
  · exact False.elim (sent rfl)
  · rename_i share shared ex
    split at sent
    · exact False.elim (sent rfl)
    · rename_i fresh
      exact ⟨fresh, fun h => Option.some_ne_none _ (ex.symm.trans h)⟩

/-- Every nonempty reply to a selected, freshly built offer yields a
complete client protocol trace. No hypothesis about client acceptance,
server key agreement, or successful verification is required. -/
public theorem accepts_emitted (derive : Issuance.Derive) (s : Site.State)
    (seedLen : s.seed.length = 64) {slot : Service.Slot} {d : Service.Draft}
    (openSlot : slot.consumed = false)
    (chosen : front.select (profile (issuer derive) s.seed) slot = some d)
    {client : Hello} {build : Trace}
    (built : Runs (buildClientHello (profile (issuer derive) s.seed).cfg)
      build (client,Codec.encode d.offer) [])
    (sent : ((Direct.responder front).respond (secret s.seed) s.coins.val slot d).1 ≠ []) :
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
  obtain ⟨_,_,ok⟩ := selected_offer chosen
  exact protocol_of_build derive s seedLen openSlot chosen
    (emitted_checks ok.chosen sent).1 built
    (fun _ _ sel => (emitted_checks sel sent).2)

end TlsAuthentication.Witness.Site.Example
