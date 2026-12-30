module

public import TlsAuthentication.Foundations.GenHashFields
import all TlsAuthentication.Foundations.DrawDictionaryFlight
import all TlsAuthentication.Foundations.Framing
import all TlsAuthentication.Targets.Client
import all TlsAuthentication.Targets.Game
import all tls.ClientComp
import all tls.Wire

/-! # The first transcript query is the replayed ClientHello

For both uses of the hash game, keep the witness from the given
section. Equality of recorded captures identifies its first offer
with the output of the same build on the fixed suffix.
-/

namespace TlsAuthentication.Foundations.Generator.Machine
open Targets Composition Experiment Circuit Spec.TlsConn Spec.TlsClient Recorder.Progress
open Origins.ShareCases (replay)

variable {Ω S : Type} {d : Deployment Ω S} {plan : ServicePlan S} {en : Enrollment Ω}
  {q : Resources} {u v : Ω} {xs : List Reply} {n : Nat} {bs : Bytes} {a : d.Attacker}
open Origins.SessionProduct (Split)
open Origins.TranscriptReplay (work select Fields Represents)
open Dictionary (nonce)

variable {P : Ω → Prop} {ε : Rat} {e : Advantages} {depth base : Nat}
open Origins (SignedOmission)
open Dictionary (Hit)
open Origins.TranscriptReplay (ObservedFields)
variable {z : Ω × Bytes} {part : Partition Ω} {side : Bool} {seed : Bytes}
  {seen : Bytes → Fields → Prop}


@[expose] public def Question (d : Deployment Ω S) (z : Ω × Bytes)
    (seed first : Bytes) : Prop :=
  ∃ hello, Runs (buildClientHello (d.publicInput z.1).cfg)
    ((replay (seed ++ z.2) (schedule (d.publicInput z.1).cfg)).map Receipt.event) (hello,first) []

public theorem Question.length (env : Conditional.Environment d plan en q)
    (hz : d.law.support z.1) (h : Question d z seed bs) : bs.length ≤ 16384 := by
  obtain ⟨_,built⟩ := h
  exact Nat.le_trans (Framing.initial_size built) (env.framing z.1 hz)

public theorem slice_question (env : Conditional.Environment d plan en q)
    (hu : d.law.support u) (hz : d.law.support z.1) (row : Slice d plan en q a P z u)
    {view : Observation} {last : Spec.TlsConn.State} {t : Trace} {b : Wire} {w : Flight}
    (done : Composition.execute (spec d.address) (d.game.sample a u).input = .done view)
    (cap : Captured (Recorder.instrument Recorder.actual) d.address (d.game.sample a u)
      view last t b w) :
    Question d z (nonce d a u) (Wire.bytes b.clientHello) := by
  obtain ⟨_,xs,right,⟨_,obs,last',t',b',w',run,other,pref,demand⟩,⟨g,setup,rfl⟩,same⟩ := row
  rw [done] at run
  cases run
  have equal := (Recorder.actual_recording d env.clock env.framing).unique a u view
    last t b w last' t' b' w' hu cap other
  rw [equal.2.2.1]
  obtain ⟨hello,built,_⟩ := rebuild_sent env hu other pref demand
  unfold rebuild at built
  rw [match_unpack env hu hz demand same] at built
  exact ⟨hello,((rebuild_supplied env hz).mp built).2⟩

@[expose] public def Questions (d : Deployment Ω S) (plan : ServicePlan S) (en : Enrollment Ω)
    (q : Resources) (a : d.Attacker) (P : Ω → Prop) (seen : Bytes → Fields → Prop) :=
  ∀ z : Ω × Bytes, d.law.support z.1 → ∀ u, d.law.support u → Slice d plan en q a P z u →
    (nonce d a u).length = 32 ∧ ∃ fields, seen (nonce d a u) fields ∧
      Question d z (nonce d a u) fields.first

public theorem omission_questions (env : Conditional.Environment d plan en q) :
    Questions d plan en q a (Hit d q a SignedOmission) (ObservedFields d q a) := by
  intro z hz u hu row
  have len := (Dictionary.represented env hu row.1).2
  obtain ⟨meter,view,done,_,_,last,t,b,w,cap,flag,_,op,peer,c,signed,_,eq⟩ := row.1
  have name := Dictionary.chosen env hu (a := a) (bs := Origins.firstRandom b)
    ⟨view,last,t,b,w,done,cap,rfl⟩
  refine ⟨len,_,⟨u,hu,meter,view,last,t,b,w,op,peer,c,done,cap,name.symm,flag,signed,eq,rfl⟩,?_⟩
  exact slice_question env hu hz row done cap

public theorem session_questions (env : Conditional.Environment d plan en q) :
    Questions d plan en q a (Digest d q a) (witnessed d q a) := by
  intro z hz u hu row
  have len := (Dictionary.represented env hu row.1.1).2
  obtain ⟨req,view,last,t,b,w,l,r,done,cap,digest⟩ := row.1
  have name := Dictionary.chosen env hu (a := a) (bs := Origins.firstRandom b)
    ⟨view,last,t,b,w,done,cap,rfl⟩
  refine ⟨len,_,⟨u,hu,req,view,last,t,b,w,l,r,done,cap,name.symm,digest,rfl⟩,?_⟩
  exact slice_question env hu hz row done cap

end TlsAuthentication.Foundations.Generator.Machine
