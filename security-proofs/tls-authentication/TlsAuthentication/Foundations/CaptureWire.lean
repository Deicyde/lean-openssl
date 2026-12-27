module

public import TlsAuthentication.Foundations.Capture
public import TlsAuthentication.Witness.ClientOffer
import all TlsAuthentication.Witness.ClientOffer
import all TlsAuthentication.Foundations.Framing
import all TlsAuthentication.Handshake
import all tls.ClientComp
import all tls.Messages.ClientHello
import all tls.Messages.Session
import all tls.Messages.HelloChecks
import all tls.Wire
import all tls.Wire.Presentation
import all tls.Wire.PresentationTheorems

/-!
# Reading the private handshake trace

The parser has no access to the configuration, server log, security
assumptions, or even the host tape. It decodes the framed offers and
replays the client's own private share generation from the recorded
action answers. Its correctness lemmas apply to arbitrary configurations.
-/

namespace TlsAuthentication.Targets.Recorder
open Spec.TlsConn Spec.Tlsext Spec.TlsClient Spec.Tlsext.Presentation
open Foundations

private def decodeFlight (a : Handshake) (again : Option (Incoming × Handshake)) :
    Trace → Option Wire
  | [.incoming server, .incoming ee, .incoming cert, .incoming cv, .incoming fin,
      .action (.send _) _] =>
    some ⟨a, again, server, ee, none, cert, cv, fin⟩
  | [.incoming server, .incoming ee, .incoming req, .incoming cert, .incoming cv,
      .incoming fin, .action (.send _) _] =>
    some ⟨a, again, server, ee, some req, cert, cv, fin⟩
  | _ => none

private def afterOffer (a : Handshake) : Trace → Option Wire
  | .incoming retry :: .action (.send [next]) _ :: rest => do
      let m ← Codec.decodeExact next
      decodeFlight a (some (retry,m)) rest
  | rest => decodeFlight a none rest

/-- Recover the list of original framed messages, including a possible
retry and an optional CertificateRequest. -/
public def readWire (t : Trace) : Option Wire :=
  match Wire.traffic t with
  | .action (.send [bs]) _ :: rest => (Codec.decodeExact bs).bind fun m => afterOffer m rest
  | _ => none

private theorem decoded (m : Handshake) :
    Codec.decodeExact (Wire.bytes m) = some m :=
  (LawfulCodec.decodeExact_eq_some_iff _ m).mpr (Witness.Site.Direct.encoded m)

public theorem readWire_eq {t : Trace} {b : Wire} (h : b.Records t) :
    readWire t = some b := by
  obtain ⟨final, out⟩ := h
  unfold readWire
  rw [out]
  cases b with
  | mk first retry sh ee req cert cv fin =>
    cases retry with
    | none => cases req <;> simp only [Wire.exchanges, Option.toList_none, Option.toList_some,
        List.flatMap_nil, List.map_nil, List.map_cons, List.cons_append, List.nil_append,
        decoded, Option.bind_some] <;> rfl
    | some pair =>
      obtain ⟨hrr, second⟩ := pair
      cases req <;> simp only [Wire.exchanges, Option.toList_none, Option.toList_some,
        List.flatMap_cons, List.flatMap_nil, List.map_nil, List.map_cons, List.cons_append,
        List.nil_append, decoded, Option.bind_some] <;>
        rw [afterOffer, decoded] <;> rfl

private def answer : (op : ClientAction) → Step → Option op.Result
  | .draw _ _, .action (.draw _ _) bytes => some bytes
  | .now, .action .now n => some n
  | .send _, .action (.send _) _ => some ()
  | .sendChangeCipherSpec, .action .sendChangeCipherSpec _ => some ()
  | .setReadKeys _, .action (.setReadKeys _) _ => some ()
  | .setWriteKeys _, .action (.setWriteKeys _) _ => some ()
  | .updateReadKeys _, .action (.updateReadKeys _) _ => some ()
  | _, _ => none

private theorem answer_self (op : ClientAction) (v : op.Result) :
    answer op (.action op v) = some v := by
  cases op <;> rfl

/-- Read action results along an already verified computation. This is a
decoder, not an alternative acceptance test. -/
public def replay {α : Type} : ClientComp α → Trace → Option (α × Trace)
  | .pure x, t => some (x,t)
  | .awaitMessage _ next, .incoming m :: rest => replay (next m) rest
  | .action op next, x :: rest => (answer op x).bind fun y => replay (next y) rest
  | _, _ => none

public theorem replay_eq {α : Type} {p : ClientComp α} {x : α} {t u : Trace}
    (h : Runs p t x u) : replay p t = some (x,u) := by
  induction h with
  | done => rw [replay]
  | recv _ _ _ ih => rw [replay]; exact ih
  | act _ _ ih => rw [replay, answer_self]; exact ih

private theorem share_group {g : NamedGroup} {t u : Trace} {x : KeyShareEntry × PrivateKey}
    (h : Runs (keyShare g) t x u) : x.1.group = g := by
  unfold keyShare at h
  split at h
  · obtain ⟨_,_,_,h⟩ := Runs.bind_iff.mp h
    obtain ⟨_,_,_,h⟩ := Runs.bind_iff.mp h
    obtain ⟨_,_,_,h⟩ := Runs.bind_iff.mp h
    split at h
    · cases h
    obtain ⟨_,_,_,h⟩ := Runs.bind_iff.mp h
    obtain ⟨_,_,_,h⟩ := Runs.bind_iff.mp h
    split at h
    · obtain ⟨_,_,_,h⟩ := Runs.bind_iff.mp h
      cases h
      rfl
    · cases h
  · split at h
    · obtain ⟨_,_,_,h⟩ := Runs.bind_iff.mp h
      obtain ⟨_,_,_,h⟩ := Runs.bind_iff.mp h
      obtain ⟨_,_,_,h⟩ := Runs.bind_iff.mp h
      cases h
      rfl
    · cases h

private theorem key_groups (groups : List NamedGroup) (saved : List (KeyShareEntry × PrivateKey))
    {t u : Trace} {keys : List (KeyShareEntry × PrivateKey)}
    (h : Runs (List.mapM.loop keyShare groups saved) t keys u) :
    (keys.map Prod.fst).map KeyShareEntry.group =
      (saved.reverse.map Prod.fst).map KeyShareEntry.group ++ groups := by
  induction groups generalizing saved t with
  | nil =>
    obtain ⟨rfl, _⟩ := Runs.pure_iff.mp h
    simp
  | cons g groups ih =>
    obtain ⟨x,_,step,tail⟩ := Runs.bind_iff.mp h
    rw [ih (x :: saved) tail]
    simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil,
      List.append_assoc, List.cons_append, List.nil_append, share_group step]

/-- Reconstruct the first private offer using the encoded share group list
and the generator answers after the client random and session ID. -/
public def readFirst (bs : Bytes) (t : Trace) : Option (Hello × Trace) := do
  let offer ← clientHelloMessage bs
  let groups := (offeredShares offer).map KeyShareEntry.group
  let (keys, rest) ← replay (groups.mapM keyShare) (t.drop 2)
  return (⟨offer, none, keys⟩, rest)

public theorem readFirst_eq {cfg : Config} {h : Hello} {bs : Bytes} {t u : Trace}
    (built : Runs (buildClientHello cfg) t (h,bs) u) :
    readFirst bs t = some (h,u) := by
  unfold buildClientHello at built
  obtain ⟨_,_,draw₁,step₁⟩ := Runs.bind_iff.mp built
  obtain ⟨_,_,draw₂,step₂⟩ := Runs.bind_iff.mp step₁
  obtain ⟨keys,_,shares,step₃⟩ := Runs.bind_iff.mp step₂
  obtain ⟨_,_,vec,step₄⟩ := Runs.bind_iff.mp step₃
  obtain ⟨⟨offer,bytes⟩,_,ok,step₅⟩ := Runs.bind_iff.mp step₄
  obtain rfl := Runs.perform_iff.mp draw₁
  obtain rfl := Runs.perform_iff.mp draw₂
  obtain ⟨_,rfl⟩ := orInternal_ok vec
  obtain ⟨made,rfl⟩ := orInternal_ok ok
  obtain ⟨pair,rfl⟩ := Runs.pure_iff.mp step₅
  cases pair
  obtain ⟨parsed,recovered⟩ := Witness.Site.Example.offer_decoded made
  have groups := key_groups cfg.keyShareGroups [] shares
  change (keys.map Prod.fst).map KeyShareEntry.group = cfg.keyShareGroups at groups
  unfold readFirst
  simp only [parsed, Option.bind_eq_bind, Option.bind_some, recovered, groups, List.drop_succ_cons, List.drop_zero,
    replay_eq shares]
  rfl

private theorem offer_decoded {cfg : Config} {random : Random} {sid : Bytes}
    {shares : List KeyShareEntry} {ch : ClientHello} {bs : Bytes} {cookie : Option Bytes}
    (h : makeOffer cfg random sid shares cookie = some (ch,bs)) :
    clientHelloMessage bs = some ch := by
  unfold makeOffer at h
  cases cookie
  all_goals
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_, _, h⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_, hb, h⟩ := Option.bind_eq_some_iff.mp h
    cases h
    obtain ⟨body,hm,eq⟩ := Option.map_eq_some_iff.mp hb
    exact (clientHelloMessage_eq_some_iff _ _).mpr
      ⟨⟨HandshakeType.client_hello,body⟩,rfl,Framing.items_of hm,eq⟩

private def retryKeys (h : Hello) (retry : ServerHello) (t : Trace) :
    Option (List (KeyShareEntry × PrivateKey) × Trace) :=
  match extensionData retry.extensions.items ExtensionType.key_share with
  | none => some (h.keys,t)
  | some bytes => do
    let group ← Codec.decodeExact (α := NamedGroup) bytes
    let (x,u) ← replay (keyShare group) t
    return ([x],u)

/-- On retry, reuse the first keys if no replacement group was requested. -/
public def readSecond (h : Hello) (retry : ServerHello) (bs : Bytes) (t : Trace) :
    Option (Hello × Trace) := do
  let offer ← clientHelloMessage bs
  let (keys, rest) ← retryKeys h retry t
  return ({h with retry := some (retry, offer), keys}, rest)

public theorem readSecond_eq {cfg : Config} {first h : Hello} {retry : ServerHello}
    {bs : Bytes} {t u : Trace}
    (built : Runs (buildClientHello2 cfg first retry) t (h,bs) u) :
    readSecond first retry bs t = some (h,u) := by
  unfold buildClientHello2 at built
  dsimp only at built
  split at built
  case' h_1 noneEq =>
    obtain ⟨_,_,reuse,tail⟩ := Runs.bind_iff.mp built
    obtain ⟨rfl,rfl⟩ := Runs.pure_iff.mp reuse
    have recovered : retryKeys first retry t = some (first.keys, t) := by
      rw [retryKeys, noneEq]
  case' h_2 data someEq =>
    obtain ⟨g,_,decode,share⟩ := Runs.bind_iff.mp built
    obtain ⟨k,mid,path,reused⟩ := Runs.bind_iff.mp share
    obtain ⟨_,_,reuse,tail⟩ := Runs.bind_iff.mp reused
    obtain ⟨rfl,rfl⟩ := Runs.pure_iff.mp reuse
    obtain ⟨parsed,rfl⟩ := orInternal_ok decode
    have recovered : retryKeys first retry t = some ([k], mid) := by
      rw [retryKeys, someEq]
      simp only [parsed, Option.bind_eq_bind, Option.bind_some, replay_eq path]
      rfl
  all_goals
    obtain ⟨⟨offer,bytes⟩,_,ok,out⟩ := Runs.bind_iff.mp tail
    obtain ⟨made,rfl⟩ := orInternal_ok ok
    obtain ⟨pair,rfl⟩ := Runs.pure_iff.mp out
    cases pair
    have read := offer_decoded made
    unfold readSecond
    simp only [read, Option.bind_eq_bind, Option.bind_some, recovered]
    rfl

end TlsAuthentication.Targets.Recorder
