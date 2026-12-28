module

public import TlsAuthentication.Foundations.TranscriptSelect
import all TlsAuthentication.Foundations.DrawDictionaryFlight
import all TlsAuthentication.Targets.Client
import all TlsAuthentication.Targets.Game
import all tls.Connection.State
import all Spec

/-!
# Replaying the transcript evidence of signed omissions

A supported first random may occur in many executions. The evidence
table uses one observed triple per value. The player is fixed for the
whole experiment. Neither the attacker tape nor the accepted client
state is provided to the player.
-/

namespace TlsAuthentication.Foundations.Origins.TranscriptReplay
open Targets Composition Experiment Circuit Spec.TlsConn Generator
open Generator.Dictionary (Hit Occurs nonce)
open Targets.Recorder (instrument actual)

variable {Ω S : Type} {d : Deployment Ω S} {plan : ServicePlan S} {en : Enrollment Ω}
  {q : Resources} {a : d.Attacker} {u : Ω}

@[expose] public def ObservedFields (d : Deployment Ω S) (q : Resources) (a : d.Attacker)
    (bs : Bytes) (f : Fields) : Prop :=
  ∃ u, d.law.support u ∧ ¬ Meter.Overrun d q.draws a u ∧
    ∃ view last t b w op peer c,
      Composition.execute (spec d.address) (d.game.sample a u).input = .done view ∧
      Captured (instrument actual) d.address (d.game.sample a u) view last t b w ∧
      firstRandom b = bs ∧ b.sentinel = true ∧ Signed (d.game.log a u view) op peer c ∧
      c.signedBytes peer.beforeFinished.suite = signedBytes w ∧
      f = ⟨Wire.bytes b.clientHello,w.certified.transcript,
        c.throughCertificate peer.beforeFinished.suite⟩

private theorem seen (env : Conditional.Environment d plan en q) (hu : d.law.support u)
    (hit : Hit d q a SignedOmission u) :
    ∃ f, ObservedFields d q a (nonce d a u) f := by
  obtain ⟨meter,view,done,_,_,last,t,b,w,cap,flag,_,op,peer,c,signed,_,eq⟩ := hit
  have name := Dictionary.chosen env hu (a := a) (bs := firstRandom b)
    ⟨view,last,t,b,w,done,cap,rfl⟩
  exact ⟨_,u,hu,meter,view,last,t,b,w,op,peer,c,done,cap,name.symm,flag,signed,eq,rfl⟩

public theorem valid (env : Conditional.Environment d plan en q) {bs : Bytes} {f : Fields}
    (evidence : ObservedFields d q a bs f) : Represents bs f := by
  obtain ⟨u,_,_,view,last,t,b,w,op,peer,c,_,cap,rfl,flag,signed,eq,rfl⟩ := evidence
  intro player result first left right
  unfold TranscriptHash.Win
  dsimp only
  dsimp only [result] at first left right
  rw [first,left,right]
  exact omitted_digest_inputs env.server cap flag signed eq

@[expose] public noncomputable def hashWork (d : Deployment Ω S) (q : Resources)
    (a : d.Attacker) := work d.law (Hit d q a SignedOmission) (nonce d a)
      (select (ObservedFields d q a))

/-- A single one-query player represents every nonce witnessed by an
actual metered signed omission. There is no agreement or size premise. -/
public theorem program (env : Conditional.Environment d plan en q) (a : d.Attacker) :
    ∃ p, Oracle.Eligible ⟨hashWork d q a,1,0⟩ p ∧
      ∀ u, d.law.support u → Hit d q a SignedOmission u →
        ∀ bs, Occurs d a u bs → TranscriptHash.Win bs p := by
  have len (u) (hu : d.law.support u) (h : Hit d q a SignedOmission u) :
      (nonce d a u).length = 32 := (Dictionary.represented env hu h).2
  obtain ⟨p,fit,ok⟩ := compile len
    (fun _ hu hit => valid env (select_spec (seen env hu hit)))
  exact ⟨p,fit,fun u hu hit bs occ => (Dictionary.chosen env hu occ) ▸ ok u hu hit⟩

@[expose] public noncomputable def generatorWork (d : Deployment Ω S) (plan : ServicePlan S)
    (en : Enrollment Ω) (q : Resources) (a : d.Attacker) :=
  Dictionary.price q (Dictionary.inputs d plan en q a SignedOmission).length

/-- Simultaneous implementation for both games at explicit, potentially
large costs. The readout rejects a rejected draw. For the ideal case the
first 32 bytes alone determine which transcript evidence to return. -/
public theorem both (env : Conditional.Environment d plan en q) (a : d.Attacker) :
    ∃ c p, Oracle.Eligible ⟨generatorWork d plan en q a,q.draws,q.draws⟩ (detector c) ∧
      Oracle.Eligible ⟨hashWork d q a,1,0⟩ p ∧
      CoversFlight d plan en q (instrument actual) a SignedOmission (reads c) ∧
      (∀ u, d.law.support u → ¬ Oracle.guess (Oracle.eval c (Probe.aux d plan en u ++ [false]))) ∧
      ∀ u, d.law.support u → ∀ bs : Bytes, bs.length = 32 →
        reads c (Probe.aux d plan en u) bs → TranscriptHash.Win bs p := by
  obtain ⟨p,fit,win⟩ := program env a
  let xs := Dictionary.inputs d plan en q a SignedOmission
  refine ⟨Dictionary.final q xs,p,?_,fit,Dictionary.accepts_real env,
    fun _ hu => Dictionary.rejects_failure env hu,?_⟩
  · exact Dictionary.priced env.cost xs
  · intro u hu bs len ok
    obtain ⟨v,hv,hit,_,_,_,occ⟩ := Dictionary.accepts_ideal env hu len ok
    exact win v hv hit _ occ

end TlsAuthentication.Foundations.Origins.TranscriptReplay
