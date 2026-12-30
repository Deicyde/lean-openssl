module

public import TlsAuthentication.Foundations.OfferRead
import all TlsAuthentication.Foundations.OfferRead
import all TlsAuthentication.Foundations.CaptureBinding
import all TlsAuthentication.Foundations.OriginsRandom
import all TlsAuthentication.Foundations.OriginsSession
import all TlsAuthentication.Foundations.ShareCasesNegotiated
import all TlsAuthentication.Foundations.SessionGeneralExchange
import all TlsAuthentication.Foundations.SessionGeneralService
import all TlsAuthentication.Foundations.SessionGeneralClient
import all TlsAuthentication.Foundations.SessionGeneralKeys
import all TlsAuthentication.Targets.Client
import all TlsAuthentication.Targets.Game
import all TlsAuthentication.Handshake
import all tls.Messages.ClientHello
import all tls.Messages.Session
import all tls.ClientComp
import all tls.Wire

/-! # The exchange mismatch depends only on the draws used for negotiation

Retain the exact offers, keys and server messages and drop later
certificate verification draws. A retry is kept whenever its builder
uses the original private keys without further requests.
-/

namespace TlsAuthentication.Foundations.Generator
open Targets Composition Experiment Circuit Spec.TlsConn Spec.TlsClient Recorder.Progress
open Origins.ShareCases (replay)

variable {Ω S : Type} {d : Deployment Ω S} {plan : ServicePlan S} {en : Enrollment Ω}
  {q : Resources} {u v : Ω} {xs : List Reply} {n : Nat} {bs : Bytes}

open Spec.Tlsext Origins
variable {t tail : Trace} {b : Wire} {cfg : Config} {s : Session}

@[expose] public def NewShare (cfg : Config) (b : Wire) (t : Trace) : Prop :=
  ∃ hrr second first rest retry,
    b.retry = some (hrr,second) ∧
    Runs (buildClientHello cfg) t (first,Wire.bytes b.clientHello)
      (.action (.send [Wire.bytes b.clientHello]) () :: .incoming hrr ::
       .action .sendChangeCipherSpec () :: rest) ∧
    readHelloRetryRequest first hrr = .ok (some retry) ∧
    retryRequests cfg first retry ≠ []

private theorem only_draws (xs : List Reply) : events (xs.map event) = xs.map event := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact congrArg (List.cons _) ih

private theorem offer_steps {h : Hello} (hs : b.Hellos cfg t h tail)
    (pref : xs.map event <+: t) (demand : xs.map Prod.fst = requests cfg)
    (keep : ¬ NewShare cfg b t) (after : Trace) (no : events after = []) :
    ∃ trace, b.Hellos cfg trace h after ∧ events trace = xs.map event := by
  obtain ⟨first,more,built,next⟩ := hs
  have build := rebase built pref demand
  cases again : b.retry with
  | none =>
    rw [again] at next
    refine ⟨_,⟨first,.incoming b.serverHello :: after,
      build (.action (.send [Wire.bytes b.clientHello]) () :: .incoming b.serverHello :: after),?_⟩,?_⟩
    · rw [again]; exact ⟨rfl,next.2⟩
    · rw [events_append,only_draws]
      change _ ++ events after = _
      rw [no,List.append_nil]
  | some pair =>
    obtain ⟨hrr,second⟩ := pair
    rw [again] at next
    obtain ⟨retry,rest,rfl,read,secondRun⟩ := next
    have empty : retryRequests cfg first retry = [] :=
      Classical.byContradiction fun bad => keep ⟨_,_,_,_,_,again,built,read,bad⟩
    obtain ⟨ys,eq,len⟩ := second_requests secondRun
    rw [empty] at len
    have none := List.map_eq_nil_iff.mp len
    subst ys
    let rest' : Trace := [.action (.send [Wire.bytes second]) (), .incoming b.serverHello] ++ after
    let more' : Trace := .incoming hrr :: .action .sendChangeCipherSpec () :: rest'
    refine ⟨_,⟨first,more',build (.action (.send [Wire.bytes b.clientHello]) () :: more'),?_⟩,?_⟩
    · rw [again]
      exact ⟨retry,rest',rfl,read,shift_tail secondRun [] eq rest'⟩
    · rw [events_append,only_draws]
      change _ ++ events after = _
      rw [no,List.append_nil]

public theorem negotiated_prefix (neg : b.Negotiated cfg t s tail)
    (pref : xs.map event <+: t) (demand : xs.map Prod.fst = requests cfg)
    (keep : ¬ NewShare cfg b t) :
    ∃ trace, b.Negotiated cfg trace s [] ∧ events trace = xs.map event := by
  obtain ⟨hello,initial,hellos,accepted,ee,req⟩ := neg
  let after : Trace := [.action (.setReadKeys initial.serverHandshakeSecret) (),
    .incoming b.extensions] ++ b.request.toList.map Step.incoming ++ []
  have no : events after = [] := by
    unfold after
    cases b.request <;> rfl
  obtain ⟨trace,hs,draws⟩ := offer_steps hellos pref demand keep after no
  exact ⟨trace,⟨hello,initial,hs,shift_tail accepted [] rfl after,ee,req⟩,draws⟩

public theorem offer_cases {Ξ : Type} {project : Ξ → Ω} {tape : Ξ → Bytes}
    {x : Ξ} {a : d.Attacker}
    {v : Observation} {last : Spec.TlsConn.State} {w : Flight}
    (env : Conditional.Environment d plan en q) (hu : d.law.support u)
    (hv : d.law.support (project x)) (within : ¬ Meter.Overrun d q.draws a u)
    (done : Composition.execute (spec d.address) (d.game.sample a u).input = .done v)
    (cap : Captured (Recorder.instrument Recorder.actual) d.address (d.game.sample a u) v last t b w)
    (different : Divergence (d.game.publicInput u)
      (d.game.log a u v) last b w)
    (pref : xs.map event <+: t) (demand : xs.map Prod.fst = requests (d.publicInput u).cfg)
    (len : (tape x).length = q.draws)
    (matchInput : ReplayInput.Same (sent d plan en u xs) (supplied d plan en (project x) n (tape x))) :
    ∃ op peer c, Signed (d.game.log a u v) op peer c ∧
      op.key = w.key ∧ op.sid < plan.slots ∧
      (DigestEvent b w peer c ∨ NewShare (d.publicInput u).cfg b t ∨ ShareCases.Mismatch d plan project tape x ∨ ChangedFinished w peer) := by
  have honest := env.server
  obtain ⟨op,peer,c,signed,key,cases⟩ := session_cases honest cap different
  have lt := (issued_random honest a u v signed.issued).1
  refine ⟨op,peer,c,signed,key,lt,?_⟩
  rcases cases with digest | ⟨_,_,retry⟩ | ⟨common,_,_,_,bad | ⟨_,_,digest | changed⟩⟩
  · exact .inl (.inl digest)
  · exact .inl (.inr (.inl retry))
  · obtain ⟨_,sh,enc,_,server⟩ := issued_selection honest a u v signed.issued
    have bodies := congrArg (fun m : Handshake => m.body.items) common.server
    obtain ⟨_,_,_,_,_,_,_,_,_,_,⟨_,neg⟩,_⟩ := cap.2.2.2.2.2.2.1
    by_cases extra : NewShare (d.publicInput u).cfg b t
    · exact .inr (.inl extra)
    obtain ⟨trace,slice,draws⟩ := negotiated_prefix neg pref demand extra
    obtain ⟨pub,tapes,equal⟩ := decode_offer env hu hv demand matchInput
    have volumeEq : volume (offerRow 1 xs) = volume (schedule (d.publicInput (project x)).cfg) := by
      rw [volume,volume,schedule,← pub,← demand,offerRow,List.map_map,List.map_map,List.map_map]
      rfl
    have fit := metered env hu within done cap pref
    rw [volumeEq,← len] at fit
    have row := (ReplayServer.fields env.coins hu hv tapes op.sid lt).1
    change ServerSelection (d.server.ephemeral (d.initial u) op.sid) peer sh at server
    rw [row] at server
    change b.Negotiated (d.publicInput u).cfg trace w.before [] at slice
    rw [pub] at slice
    exact .inr (.inr (.inl ⟨op.sid,lt,trace,_,fit,draws.trans equal,b,_,_,sh,peer,
      slice,bodies.trans enc,server,
      (common.negotiation honest cap signed).1,bad⟩))
  · exact .inl (.inr (.inr digest))
  · exact .inr (.inr (.inr changed))


end TlsAuthentication.Foundations.Generator
