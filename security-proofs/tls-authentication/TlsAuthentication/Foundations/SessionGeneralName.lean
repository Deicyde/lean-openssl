module

public import TlsAuthentication.Foundations.SessionGeneralClient
import all TlsAuthentication.Foundations.SignatureTag

public import TlsAuthentication.Foundations.Signatures
public import TlsAuthentication.Targets.Client
import all TlsAuthentication.Foundations.Framing
import all TlsAuthentication.Signature
import all TlsAuthentication.Transcript
import all tls.Config
import all tls.ClientComp
import all tls.Messages.Authentication
import all tls.Messages.Extensions
import all tls.Messages.KeyExchange
import all tls.Messages.Session
import all tls.Messages.HelloChecks
import all tls.Messages.ClientHello
import all tls.Wire
import all tls.WireTheorems
import all tls.Wire.Presentation
import all tls.Wire.PresentationTheorems

/-!
# SNI agreement from the actual advertised name

The effective ClientHello contains the configured host verbatim. A
logged service name selecting this offer must equal that host, even
after a retry. No uniqueness hypothesis on the directory is needed.
-/

namespace TlsAuthentication.Foundations.Origins
open Targets Experiment Composition Spec.TlsConn Spec.TlsClient Spec.Tlsext
open Spec.Tlsext.Presentation

local instance : LawfulCodec ServerName :=
  LawfulCodec.ofFields (β := ServerName) (fun s => (s.name_type,s.name))
    (fun p => ⟨p.1,p.2⟩) (fun _ => rfl) (fun _ => rfl)

local instance : LawfulCodec ServerNameList :=
  LawfulCodec.ofFields (β := ServerNameList) (·.server_name_list)
    (⟨·⟩) (fun _ => rfl) (fun _ => rfl)

private theorem built_name {cfg : Config} {random : Random} {sid : Bytes}
    {shares : List KeyShareEntry} {extra : Option Bytes} {ch : ClientHello} {bs : Bytes}
    (h : makeOffer cfg random sid shares extra = some (ch,bs)) :
    ∀ name, Service.Names ch name → name = cfg.host := by
  unfold makeOffer at h
  obtain ⟨groups,_,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨schemes,hs,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨versions,_,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨entries,_,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨host,hh,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨names,hn,h⟩ := Option.bind_eq_some_iff.mp h
  cases extra
  all_goals
    obtain ⟨cookie,_,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨tls12,h12,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨g,eg,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨s,es,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨v,_,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨p,_,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨k,_,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨n,en,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨session,_,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨suites,_,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨compression,_,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨ext,he,h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨bytes,_,h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    intro name offered
    obtain ⟨e,items,item,only,decode,one,_,value⟩ := offered
    have member : n ∈ [e] := by
      rw [← only]
      refine List.mem_filter.mpr ⟨?_,beq_iff_eq.mpr (Signatures.ext_eq en).1⟩
      simp only [ClientHello.extensionList,Option.map_some,Option.getD_some,Framing.items_of he]
      exact List.mem_append_right _ List.mem_cons_self
    have eq := List.mem_singleton.mp member
    rw [← eq,(Signatures.ext_eq en).2] at decode
    have same : (⟨names⟩ : ServerNameList) = items := Option.some.inj
      (((LawfulCodec.decodeExact_eq_some_iff _ _).mpr rfl).symm.trans decode)
    subst items
    change names.items = [item] at one
    rw [Framing.items_of hn] at one
    cases (List.cons.inj one).1
    exact value.symm.trans (Framing.items_of hh)

private theorem first_name {cfg : Config} {xs ys : Trace} {hello : Hello} {bs : Bytes}
    (h : Runs (buildClientHello cfg) xs (hello, bs) ys) :
    ∀ name, Service.Names hello.offer name → name = cfg.host := by
  unfold buildClientHello at h
  obtain ⟨_, _, _, h⟩ := Runs.bind_iff.mp h
  obtain ⟨_, _, _, h⟩ := Runs.bind_iff.mp h
  obtain ⟨_, _, _, h⟩ := Runs.bind_iff.mp h
  obtain ⟨_, _, _, h⟩ := Runs.bind_iff.mp h
  obtain ⟨⟨offer, bytes⟩, _, ok, last⟩ := Runs.bind_iff.mp h
  obtain ⟨equal, _⟩ := Runs.pure_iff.mp last
  cases equal
  exact built_name (Framing.succeeds ok)

private theorem second_name {cfg : Config} {xs ys : Trace} {first hello : Hello}
    {retry : ServerHello} {bs : Bytes}
    (h : Runs (buildClientHello2 cfg first retry) xs (hello, bs) ys) :
    ∀ name, Service.Names hello.offer name → name = cfg.host := by
  unfold buildClientHello2 at h
  dsimp only at h
  split at h
  case' h_2 =>
    obtain ⟨_, _, _, h⟩ := Runs.bind_iff.mp h
    obtain ⟨_, _, _, h⟩ := Runs.bind_iff.mp h
  all_goals
    obtain ⟨_, _, _, h⟩ := Runs.bind_iff.mp h
    obtain ⟨⟨offer, bytes⟩, _, ok, last⟩ := Runs.bind_iff.mp h
    obtain ⟨equal, _⟩ := Runs.pure_iff.mp last
    cases equal
    exact built_name (Framing.succeeds ok)

public theorem negotiated_name {cfg : Config} {b : Wire} {t xs : Trace} {before : Session}
    (h : b.Negotiated cfg t before xs) :
    ∀ name, Service.Names before.offer name → name = cfg.host := by
  obtain ⟨hello, initial, hellos, accepted, _, req⟩ := h
  have same : before.offer = hello.offer := by
    refine Eq.trans ?_ (Signatures.initial_offer accepted)
    split at req
    · rw [req]; rfl
    · obtain ⟨_, rfl⟩ := request_recorded req
      rfl
  rw [same]
  obtain ⟨first, tail, made, retry⟩ := hellos
  split at retry
  · rw [retry.2.2]
    exact first_name made
  · obtain ⟨_, _, _, _, twice⟩ := retry
    exact second_name twice

variable {Ω S A : Type} {g : Game Ω S A} {plan : ServicePlan S} {a : A}
  {ω : Ω} {v : Observation} {last : State} {r : Recorder} {t : Trace} {b c : Wire}
  {peer : ServerSend} {w : Flight} {op : Signing}

public theorem CommonMessages.service_name (same : CommonMessages b c)
    (honest : HonestServer g plan)
    (cap : Captured r g.address (g.sample a ω) v last t b w)
    (signed : Signed (g.log a ω v) op peer c) :
    peer.name = (g.publicInput ω).cfg.host := by
  have offer := (same.negotiation honest cap signed).1
  have names := (issued_random honest a ω v signed.issued).2.1
  rw [offer] at names
  obtain ⟨_,_,_,_,_,_,_,_,_,_,⟨_,neg⟩,_⟩ := cap.2.2.2.2.2.2.1
  exact negotiated_name neg _ names

end TlsAuthentication.Foundations.Origins
