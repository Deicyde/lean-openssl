module

public import TlsAuthentication.Foundations.AuthGeneralPrefix
import all TlsAuthentication.Foundations.CaptureBinding
import all TlsAuthentication.Assembly
import all tls.ClientComp
import all tls.Messages.Session
import all tls.Wire
import all tls.Connection.State
import all Spec

/-!
# Online projection of a candidate for the CA game

This decoder only consumes the reference driver's first read-key
installation and the bytes supplied to the input BIO. Its result is
unchanged when either prefix grows. Support and the trust policy enter
the correctness proof, not the decoder. Constructing the simulated
prefixes and charging their implementation in the circuit model are
separate obligations.
-/

namespace TlsAuthentication.Foundations.Authority.Stream
open Targets Composition Experiment Spec.TlsConn

/-- This is an internal event of the simulated reference, never part
of the public input to the network program or to the CA challenger. -/
@[expose] public def firstKey : Trace → Option Secret
  | [] => none
  | .action (.setReadKeys secret) _ :: _ => some secret
  | _ :: rest => firstKey rest

public theorem firstKey_append {xs : Trace} {secret : Secret}
    (seen : firstKey xs = some secret) (ys : Trace) :
    firstKey (xs ++ ys) = some secret := by
  induction xs with
  | nil => cases seen
  | cons step xs ih =>
    cases step with
    | incoming m => exact ih seen
    | action op reply =>
      cases op <;> first | exact seen | exact ih seen

variable {r : Recorder} {addr : Vector UInt8 4} {x : Sample} {v : Observation}
  {last : State} {t : Trace} {b : Wire} {w : Flight}

public theorem captured_firstKey (cap : Captured r addr x v last t b w) :
    firstKey (Recorder.visible t) = some w.before.serverHandshakeSecret := by
  have selected := Recorder.same_extraction cap.2.2.2.2.1 cap.2.2.2.2.2.2.1
  obtain ⟨final,shape,_⟩ := Recorder.handshake_shape cap.2.2.2.2.2.1 selected
  rw [shape]
  unfold Recorder.preludeSteps
  cases b.retry <;> rfl

/-- Use only the visible portion of the local record-layer simulation. -/
@[expose] public def recover (limits : Limits) (steps : Trace) (feed : Bytes) : Option Bytes := do
  let secret ← firstKey (Recorder.visible steps)
  project secret limits feed

public theorem recover_append {l : Limits} {steps : Trace} {feed bs : Bytes}
    (seen : recover l steps feed = some bs) (next : Trace) (more : Bytes) :
    recover l (steps ++ next) (feed ++ more) = some bs := by
  cases found : firstKey (Recorder.visible steps) with
  | none => simp only [recover,found,Option.bind_eq_bind,Option.bind_none] at seen; contradiction
  | some secret =>
    simp only [recover,found,Option.bind_eq_bind,Option.bind_some] at seen
    simp only [recover,Recorder.visible_append,firstKey_append found,
      Option.bind_eq_bind,Option.bind_some]
    exact project_append seen more

variable {Ω S : Type} {d : Deployment Ω S} {ω : Ω} {a : d.Attacker}
  {plan : ServicePlan S} {en : Enrollment Ω} {q : Resources}

public theorem recover_capture (records : d.game.RecordFaithful r)
    (hw : d.law.support ω)
    (done : execute (spec d.address) (d.game.sample a ω).input = .done v)
    (yes : (Call.connect, Result.ret 1) ∈ v.log)
    (cap : Captured r d.address (d.game.sample a ω) v last t b w) :
    recover d.limits t (input v) = some w.certificate.body.items := by
  simp only [recover,captured_firstKey cap,Option.bind_eq_bind,Option.bind_some]
  exact project_capture records hw done yes cap

/-- Either prefix may stop as soon as the decoder returns. They need
not include any subsequent validation draws or the remaining records. -/
public theorem recover_early (records : d.game.RecordFaithful r)
    (hw : d.law.support ω)
    (done : execute (spec d.address) (d.game.sample a ω).input = .done v)
    (yes : (Call.connect, Result.ret 1) ∈ v.log)
    (cap : Captured r d.address (d.game.sample a ω) v last t b w)
    {steps : Trace} {feed bs : Bytes} (early : steps <+: t) (fed : feed <+: input v)
    (seen : recover d.limits steps feed = some bs) : bs = w.certificate.body.items := by
  have actual := recover_capture records hw done yes cap
  obtain ⟨next,rfl⟩ := early
  obtain ⟨more,eq⟩ := fed
  rw [← eq,recover_append seen] at actual
  exact Option.some.inj actual

/-- A single offset, valid on the completed run and on every prefix
where extraction has succeeded. The program need not detect denial
or the existence of an unissued edge. -/
public theorem denied_offset (env : Conditional.Environment d plan en q)
    (hw : d.law.support ω)
    (done : execute (spec d.address) (d.game.sample a ω).input = .done v)
    (yes : (Call.connect, Result.ret 1) ∈ v.log)
    (cap : Captured (Recorder.instrument Recorder.actual) d.address
      (d.game.sample a ω) v last t b w)
    (denied : ¬ (d.publicInput ω).Allows (d.publicInput ω).cfg.host w.key) :
    recover d.limits t (input v) = some w.certificate.body.items ∧
    ∃ i, i < 16384 ∧ ∀ steps, steps <+: t → ∀ feed, feed <+: input v →
      ∀ bs, recover d.limits steps feed = some bs →
        i < bs.length ∧ (en.book ω).Forgery (candidateAt bs i) := by
  have faithful := (Recorder.actual_recording d env.clock env.framing).records
  obtain ⟨raw,⟨_,i,lt,eq⟩,edge⟩ := captured_forgery env.trust env.clock hw cap denied
  have size := Recorder.captured_cap (Recorder.actual_advances _ _) done cap
  refine ⟨recover_capture faithful hw done yes cap,i,Nat.lt_of_lt_of_le lt size,?_⟩
  intro steps early feed fed bs seen
  rw [recover_early faithful hw done yes cap early fed seen]
  exact ⟨lt,eq.symm ▸ edge⟩

end TlsAuthentication.Foundations.Authority.Stream
