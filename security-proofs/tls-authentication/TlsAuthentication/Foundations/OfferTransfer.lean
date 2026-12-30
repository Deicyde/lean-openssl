module

public import TlsAuthentication.Foundations.OfferPrice
public import TlsAuthentication.Foundations.ShareCasesLaw
import all TlsAuthentication.Foundations.ShareCasesLaw
import all TlsAuthentication.Foundations.OfferReplay
import all TlsAuthentication.Foundations.SessionUnion
import all TlsAuthentication.Foundations.DrawPath
import all TlsAuthentication.Targets.Client
import all tls.Random
import all HostComp
import all Partial

/-! # A single generator comparison for the whole initial offer

The choice of request list and of readout is made before sampling the
generator experiment. The successful prefix on the ideal side is fixed
by the base point, independently of the replacement tape.
-/

namespace TlsAuthentication.Foundations.Generator
open Targets Composition Experiment Circuit Spec.TlsConn Recorder.Progress

variable {Ω Ξ S : Type} {d : Deployment Ω S} {plan : ServicePlan S} {en : Enrollment Ω}
  {q : Resources} {ε : Rat} {a : d.Attacker} {ω : Ω}
  {law : Law Ξ} {project : Ξ → Ω} {coins : Ξ → Bytes}

attribute [local irreducible] Test Rng.setup Rng.draw query

private theorem metered {view : Observation} {last : Spec.TlsConn.State}
    {t : Trace} {b : Wire} {w : Flight} {xs : List Reply}
    (env : Conditional.Environment d plan en q)
    (hw : d.law.support ω) (within : ¬ Meter.Overrun d q.draws a ω)
    (done : Composition.execute (spec d.address) (d.game.sample a ω).input = .done view)
    (cap : Captured (Recorder.instrument Recorder.actual) d.address
      (d.game.sample a ω) view last t b w) (pref : xs.map event <+: t) :
    volume (offerRow 1 xs) ≤ q.draws := by
  obtain ⟨_,_,_,_,_,_,_,charge,fee,_⟩ := Recorder.captured_draws env hw within done cap
  obtain ⟨tail,rfl⟩ := pref
  have len := charge_eq 1 (xs.map event)
  rw [receipt_row] at len
  simp only [Meter.charges,List.map_append,List.sum_append] at charge len
  omega

@[expose] public def ReadsOffer (c : Oracle.Instruction) (aux : Bits) (xs : List Reply) : Prop :=
  Oracle.guess (Oracle.eval c (aux ++ responses false [] (offerRow 1 xs)))

@[expose] public def OfferReal (d : Deployment Ω S) (plan : ServicePlan S) (en : Enrollment Ω)
    (q : Resources) (a : d.Attacker) (c : Oracle.Instruction) (u : Ω) : Prop :=
  ¬ Meter.Overrun d q.draws a u ∧ CapturedOffer d plan en a (ReadsOffer c) u

@[expose] public def OfferIdeal (d : Deployment Ω S) (plan : ServicePlan S) (en : Enrollment Ω)
    (q : Resources) (c : Oracle.Instruction) (u : Ω) (bs : Bytes) : Prop :=
  let rs := schedule (d.publicInput u).cfg
  ∃ g, (Rng.setup ⟨d.address,(d.publicInput u).epoch⟩ (d.publicInput u).cfg).run.run
      (d.host u 0) = .done g ∧
    Oracle.guess (Oracle.eval c (Probe.aux d plan en u ++
      masked rs (released d u {rng := g, ideal := List.replicate q.draws 0} rs) bs))

private theorem erase (rs : List Receipt) (tape : Bytes) :
    responses false tape rs = responses false [] rs := by
  induction rs generalizing tape with
  | nil => rfl
  | cons x xs ih =>
    rw [responses,responses,ih,List.drop_nil]
    rfl

public theorem offer_game (env : Conditional.Environment d plan en q)
    (gen : GeneratorSecurity d plan en q.generator ε)
    (joint : Product d.law law project coins q.generator.bytesPerPart)
    (a : d.Attacker) {c : Oracle.Instruction} (room : c.size + 494181 ≤ q.work) :
    d.law.probability (OfferReal d plan en q a c) ≤
      law.probability (fun x => OfferIdeal d plan en q c (project x) (coins x)) + ε := by
  obtain ⟨u,hu⟩ := d.law.exists_support
  let ref : Bytes := List.replicate q.draws 0
  have width : ref.length = q.draws := List.length_replicate
  have gap := (real_gap gen joint (schedule_eligible env hu room) width).1
  let passes := fun aux xs => ReadsOffer c aux xs ∧ volume (offerRow 1 xs) ≤ q.draws
  have front : d.law.probability (OfferReal d plan en q a c) ≤
      d.law.probability (CapturedOffer d plan en a passes) := by
    apply Origins.event_le
    rintro ω hw ⟨within,v,last,t,b,w,done,cap,xs,pref,demand,yes⟩
    exact ⟨v,last,t,b,w,done,cap,xs,pref,demand,yes,metered env hw within done cap pref⟩
  have moved := offer_transport env a passes (k := 1) (by decide)
    (Nat.le_trans (by decide) env.cost.depth)
  refine Rat.le_trans (Rat.le_trans front moved) (Rat.le_trans ?_
    (Rat.le_trans gap (Rat.add_le_add_right.mpr ?_)))
  · apply Origins.event_le
    rintro ω hw ⟨xs,⟨yes,short⟩,demand,g,last,setup,run⟩
    have layout := schedule_moves demand
    rw [schedule_fixed env.enrollment hw hu] at layout
    apply (run.route_test setup (by rw [width]; exact short : volume (offerRow 1 xs) ≤ ref.length)
      layout false c).mpr
    rw [erase]
    exact yes
  · apply Origins.event_le
    intro x hx yes
    have hw := Origins.ShareCases.marginal_support joint x hx
    have len : (coins x).length = q.draws := joint.1.1 x hx
    rw [schedule_fixed env.enrollment hu hw] at yes
    cases setup : (Rng.setup ⟨d.address,(d.publicInput (project x)).epoch⟩
        (d.publicInput (project x)).cfg).run.run (d.host (project x) 0) with
    | loops => simp only [Test,setup] at yes
    | done g => exact ⟨g,setup,(masked_test len setup _ c).mp yes⟩

end TlsAuthentication.Foundations.Generator
