module

public import TlsAuthentication.Foundations.SessionGeneralParse
import all TlsAuthentication.Foundations.SessionGeneralClient
import all TlsAuthentication.CertificateEvent
import all TlsAuthentication.Foundations.CaptureWire
import all TlsAuthentication.Foundations.SignatureTag
import all TlsAuthentication.Handshake
import all tls.Messages.ClientHello
import all tls.Messages.Session
import all tls.Messages.KeyExchange
import all tls.Messages.HelloChecks
import all tls.Messages.Extensions
import all tls.ClientComp
import all tls.KeySchedule
import all tls.Wire
import all tls.WireTheorems
import all tls.Wire.Presentation
import all tls.Wire.PresentationTheorems

/-!
# The selected client key was generated on the captured trace

Decode the actual key_share extension of both offers. The first share of
the selected group corresponds to the first local key for that group.
A retry that reuses keys retains the original trace witness.
-/

namespace TlsAuthentication.Foundations.Origins
open Targets Experiment Composition Spec.TlsConn Spec.TlsClient Spec.Tlsext Spec.Tlsext.Presentation
open Recorder

variable {Ω S A : Type} {g : Game Ω S A} {plan : ServicePlan S} {a : A}
  {ω : Ω} {v : Observation} {last : State} {r : Recorder} {t u : Trace} {b c : Wire}
  {peer : ServerSend} {w : Flight} {op : Signing} {cfg : Config}
  {hello : Hello} {s : Session} {sh : ServerHello}

local instance : LawfulCodec KeyShareEntry :=
  LawfulCodec.ofFields (β := KeyShareEntry) (fun e => (e.group,e.key_exchange))
    (fun p => ⟨p.1,p.2⟩) (fun _ => rfl) (fun _ => rfl)

local instance : LawfulCodec KeyShareClientHello :=
  LawfulCodec.ofFields (β := KeyShareClientHello) (·.client_shares)
    (⟨·⟩) (fun _ => rfl) (fun _ => rfl)

private theorem shares_recovered {ch : ClientHello} {e : KeyShareClientHello}
    (h : extensionData ch.extensionList ExtensionType.key_share = some (Codec.encode e)) :
    offeredShares ch = e.client_shares.items := by
  rw [offeredShares, h]
  simp only [Option.bind_some, (LawfulCodec.decodeExact_eq_some_iff _ e).mpr rfl,
    Option.map_some,Option.getD_some]

private theorem shares_decoded {cfg : Config} {random : Random} {sid : Bytes}
    {shares : List KeyShareEntry} {extra : Option Bytes} {ch : ClientHello} {bs : Bytes}
    (h : makeOffer cfg random sid shares extra = some (ch,bs)) :
    offeredShares ch = shares := by
  unfold makeOffer at h
  obtain ⟨groups,_,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨schemes,hs,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨versions,_,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨entries,heKeys,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨host,_,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨names,_,h⟩ := Option.bind_eq_some_iff.mp h
  cases extra
  all_goals
    obtain ⟨cookie,_,h⟩ := Option.bind_eq_some_iff.mp h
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
    obtain ⟨bytes,_,h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    have skip (x : Extension) (xs : List Extension)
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
      simp [extensionData,List.find?,(Signatures.ext_eq ek).1]
    refine Eq.trans (shares_recovered (e := ⟨entries⟩) ?_) (Framing.items_of heKeys)
    simp only [ClientHello.extensionList, Option.map_some, Option.getD_some, Framing.items_of he,
      List.append_assoc, List.cons_append, List.nil_append]
    rw [skip g _ (by rw [(Signatures.ext_eq eg).1]; decide +kernel), old,
      skip s _ (by rw [(Signatures.ext_eq es).1]; decide +kernel),
      skip v _ (by rw [(Signatures.ext_eq ev).1]; decide +kernel),
      skip p _ (by rw [(Signatures.ext_eq ep).1]; decide +kernel),hit, (Signatures.ext_eq ek).2]

private def Generated (t : Trace) (x : KeyShareEntry × PrivateKey) : Prop :=
  ∃ pre input rest, t = pre ++ input ∧ Runs (keyShare x.1.group) input x rest

private theorem Generated.extend {x : KeyShareEntry × PrivateKey} (h : Generated u x)
    (suffix : ∃ pre, t = pre ++ u) : Generated t x := by
  obtain ⟨pre,input,rest,eq,ran⟩ := h
  obtain ⟨head,rfl⟩ := suffix
  exact ⟨head ++ pre,input,rest,by rw [eq,List.append_assoc],ran⟩

private theorem Generated.of_run {x : KeyShareEntry × PrivateKey} {g : NamedGroup}
    (ran : Runs (keyShare g) t x u) : Generated t x := by
  exact ⟨[],t,u,rfl,by rw [share_group ran]; exact ran⟩

private theorem keys_run (groups : List NamedGroup) (saved : List (KeyShareEntry × PrivateKey))
    {keys : List (KeyShareEntry × PrivateKey)}
    (h : Runs (List.mapM.loop keyShare groups saved) t keys u) :
    ∀ x ∈ keys, x ∈ saved ∨ Generated t x := by
  induction groups generalizing saved t with
  | nil =>
    obtain ⟨rfl,_⟩ := Runs.pure_iff.mp h
    intro x hx
    exact .inl (List.mem_reverse.mp hx)
  | cons group groups ih =>
    obtain ⟨key,_,hk,rest⟩ := Runs.bind_iff.mp h
    intro x hx
    rcases ih (key :: saved) rest x hx with here | later
    · rcases List.mem_cons.mp here with rfl | mem
      · exact .inr (.of_run hk)
      · exact .inl mem
    · exact .inr (later.extend hk.suffix)

private def KeyOrigin (t : Trace) (h : Hello) : Prop :=
  offeredShares h.offer = h.keys.map Prod.fst ∧ ∀ x ∈ h.keys, Generated t x

private theorem first_keys {bytes : Bytes}
    (ran : Runs (buildClientHello cfg) t (hello,bytes) u) : KeyOrigin t hello := by
  unfold buildClientHello at ran
  obtain ⟨_,_,a,ran⟩ := Runs.bind_iff.mp ran
  obtain ⟨_,_,b,ran⟩ := Runs.bind_iff.mp ran
  obtain ⟨_,_,keys,ran⟩ := Runs.bind_iff.mp ran
  obtain ⟨_,_,_,ran⟩ := Runs.bind_iff.mp ran
  obtain ⟨⟨_,_⟩,_,made,last⟩ := Runs.bind_iff.mp ran
  obtain ⟨eq,_⟩ := Runs.pure_iff.mp last
  cases eq
  refine ⟨shares_decoded (Framing.succeeds made),?_⟩
  intro x hx
  rcases keys_run cfg.keyShareGroups [] keys x hx with mem | gen
  · contradiction
  · exact (gen.extend b.suffix).extend a.suffix

private theorem second_keys {first : Hello} {bytes : Bytes} {start : Trace}
    (original : KeyOrigin t first) (suffix : ∃ pre, t = pre ++ start)
    (ran : Runs (buildClientHello2 cfg first sh) start (hello,bytes) u) :
    KeyOrigin t hello := by
  unfold buildClientHello2 at ran
  dsimp only at ran
  split at ran
  · obtain ⟨_,_,use,ran⟩ := Runs.bind_iff.mp ran
    obtain ⟨rfl,_⟩ := Runs.pure_iff.mp use
    obtain ⟨⟨_,_⟩,_,made,last⟩ := Runs.bind_iff.mp ran
    obtain ⟨eq,_⟩ := Runs.pure_iff.mp last
    cases eq
    exact ⟨shares_decoded (Framing.succeeds made),original.2⟩
  · obtain ⟨_,_,group,ran⟩ := Runs.bind_iff.mp ran
    obtain ⟨_,_,key,ran⟩ := Runs.bind_iff.mp ran
    obtain ⟨_,_,use,ran⟩ := Runs.bind_iff.mp ran
    obtain ⟨rfl,_⟩ := Runs.pure_iff.mp use
    obtain ⟨⟨_,_⟩,_,made,last⟩ := Runs.bind_iff.mp ran
    obtain ⟨eq,_⟩ := Runs.pure_iff.mp last
    cases eq
    refine ⟨shares_decoded (Framing.succeeds made),?_⟩
    intro x hx
    cases List.mem_singleton.mp hx
    exact ((Generated.of_run key).extend group.suffix).extend suffix

private theorem effective_keys (h : b.Hellos cfg t hello u) : KeyOrigin t hello := by
  obtain ⟨first,tail,made,more⟩ := h
  have original := first_keys made
  split at more
  · rw [more.2.2]; exact original
  · obtain ⟨_,rest,rfl,_,again⟩ := more
    refine second_keys original ?_ again
    obtain ⟨pre,cut⟩ := made.suffix
    exact ⟨pre ++ [.action (.send [Wire.bytes b.clientHello]) (),.incoming _,.action .sendChangeCipherSpec ()],
      by rw [cut,List.append_assoc]; rfl⟩

end TlsAuthentication.Foundations.Origins
