module

public import TlsAuthentication.Foundations.GeneratorCapture
public import TlsAuthentication.Foundations.GeneratorProbe
public import TlsAuthentication.Foundations.NonceCover
public import TlsAuthentication.Foundations.SignatureResidual
public import TlsAuthentication.Foundations.ShapeIndependent

/-!
# Omission reduction with the actual generator path and two nonce charges

Only the real test must follow a genuine reference run. Its first
request and byte count are derived here. On the ideal tape either
hash charge can be discharged by counting exceptional challenges
or by exhibiting a single eligible player before sampling the nonce.
-/

namespace TlsAuthentication.Foundations.Origins
open Targets Composition Experiment Spec.TlsConn

variable {Ω S : Type} {d : Deployment Ω S} {plan : ServicePlan S}
  {en : Enrollment Ω} {q : Resources} {e : Advantages} {ε : Rat} {r : Recorder}

public theorem captured_probe (env : Conditional.Environment d plan en q)
    {ω : Ω} {a : d.Attacker} {v : Observation} {last : State} {t : Trace}
    {b : Wire} {w : Flight} (hw : d.law.support ω)
    (done : Composition.execute (spec d.address) (d.game.sample a ω).input = .done v)
    (cap : Captured (Recorder.instrument Recorder.actual) d.address
      (d.game.sample a ω) v last t b w) :
    ∃ k, ∀ i, i < 256 →
      let width := (Generator.Probe.aux d plan en ω).length
      let p := Generator.Probe.player k width i
      Oracle.Eligible q.generator p ∧ ∀ tape : Bytes, 32 ≤ tape.length → ∀ replace : Bool,
        Generator.Test d plan en ω p replace tape ↔
        Generator.Probe.bit (if replace then tape.take 32 else firstRandom b) i = true := by
  obtain ⟨k,len,pos,within,rng,next,counts,setup,draw,fits⟩ :=
    Generator.captured_request env hw done cap
  refine ⟨k,fun i inside => ⟨Generator.Probe.eligible env.cost within
    (Generator.Probe.width_bound env.cost hw) inside,?_⟩⟩
  intro tape long replace
  exact Generator.Probe.test_iff setup pos within draw fits long len rfl inside replace

@[expose] public def DrawOmission (d : Deployment Ω S) (a : d.Attacker) (ω : Ω) : Prop :=
  d.game.AtFlight (Recorder.instrument Recorder.actual) a (fun p h s b w =>
    SignedOmission p h s b w ∧ ∃ k, Generator.FirstRequest d ω (firstRandom b) k) ω

public theorem draw_omission_iff (env : Conditional.Environment d plan en q) (a : d.Attacker)
    {ω : Ω} (hw : d.law.support ω) :
    DrawOmission d a ω ↔
      d.game.AtFlight (Recorder.instrument Recorder.actual) a SignedOmission ω := by
  constructor
  · rintro ⟨v,done,yes,fresh,last,t,b,w,cap,signed,_⟩
    exact ⟨v,done,yes,fresh,last,t,b,w,cap,signed⟩
  · rintro ⟨v,done,yes,fresh,last,t,b,w,cap,signed⟩
    exact ⟨v,done,yes,fresh,last,t,b,w,cap,signed,Generator.captured_request env hw done cap⟩

@[expose] public def OmissionPrograms (d : Deployment Ω S) (plan : ServicePlan S)
    (en : Enrollment Ω) (q : Resources) (ε : Rat) : Prop :=
  ∀ a : d.Attacker, ∃ tester, Oracle.Eligible q.generator tester ∧
    (∀ ω, d.law.support ω → ¬ Meter.Overrun d q.draws a ω → DrawOmission d a ω →
      ∀ tape : Bytes, tape.length = q.draws → Generator.Test d plan en ω tester false tape) ∧
    ∀ ω, d.law.support ω → ∀ suffix : Bytes, suffix.length = q.draws - 32 →
      Generator.TwoSlices (q.limits 1) ε
        (fun nonce => Generator.Test d plan en ω tester true (nonce ++ suffix))

public theorem programs_of_circuits (env : Conditional.Environment d plan en q)
    (old : OmissionCircuits d plan en q (Recorder.instrument Recorder.actual)) :
    OmissionPrograms d plan en q ε := by
  intro a
  obtain ⟨p,price,real,ideal⟩ := old a
  refine ⟨p,price,fun ω hw within hit => real ω hw within
    ((draw_omission_iff env a hw).mp hit),?_⟩
  intro ω hw s length
  obtain ⟨player,size,replay⟩ := ideal ω s
  exact .one (.inr ⟨player,size,fun nonce hn hit =>
    ideal_replay_win (replay hw length nonce hn hit)⟩)

public theorem omission_of_programs (env : Conditional.Environment d plan en q)
    (programs : OmissionPrograms d plan en q e.hash)
    (gen : GeneratorSecurity d plan en q.generator e.generator)
    (hash : TranscriptHashSecurity (q.limits 1) e.hash) :
    OmissionEstimate d (Recorder.instrument Recorder.actual) q e := by
  intro a
  let n := q.draws - 32
  let law := Generator.trialLaw d.law n
  have width : 32 ≤ q.draws := Nat.le_trans (by decide) env.cost.draws
  have split : 32 + n = q.draws := Nat.add_sub_of_le width
  have joint : Generator.Product d.law law Prod.fst Generator.tape q.generator.bytesPerPart := by
    change Generator.Product _ _ _ _ q.draws
    exact split ▸ Generator.trial_product d.law n
  obtain ⟨tester,fits,real,ideal⟩ := programs a
  have hybrid := (gen law Prod.fst _ joint tester fits).1
  have second : law.probability (fun x =>
      Generator.Test d plan en x.1 tester true (Generator.tape x)) ≤ 2 * e.hash :=
    Generator.slice_bound d.law n hash
      (fun ω suffix nonce => Generator.Test d plan en ω tester true (nonce ++ suffix)) ideal
  rw [Rat.add_comm] at hybrid
  rw [← joint.2.1]
  have first := law.probability_le_add
    (P := fun x => ¬ Meter.Overrun d q.draws a x.1 ∧
      d.game.AtFlight (Recorder.instrument Recorder.actual) a SignedOmission x.1)
    (Q := fun x => Generator.Test d plan en x.1 tester false (Generator.tape x))
    (Bad := fun _ => False) (by
      intro x hx _ hit
      have hw := ((Generator.trial_support _ _ _).mp hx).1
      exact real _ hw hit.1 ((draw_omission_iff env a hw).mpr hit.2) _ (joint.1.1 x hx))
  rw [law.probability_false,Rat.add_zero] at first
  exact Rat.le_trans first (Rat.le_trans hybrid (Rat.add_le_add_left.mpr second))

public theorem transcript_of_programs (env : Conditional.Environment d plan en q)
    (gen : GeneratorSecurity d plan en q.generator e.generator)
    (sig : SignatureSecurity d.game plan.signCoins plan.slots
      (q.limits d.limits.rounds) e.signature)
    (hash : TranscriptHashSecurity (q.limits 1) e.hash)
    (rest : Signatures.Residual d plan en q (Recorder.instrument Recorder.actual) e.signature)
    (old : OmissionPrograms d plan en q e.hash)
    (v : VerifiedImplementation d.address) (hr : Recording d r)
    (pki : d.game.AuthorizationBound r (budget d v plan q e)) :
    d.game.TranscriptBound r (budget d v plan q e) := by
  have full := Recorder.actual_recording d env.clock env.framing
  apply (d.game.transcript_bound_independent full.all hr.all full.records hr.records _).mp
  exact transcript_of_new env.server
    ((d.game.authorization_bound_independent hr.all full.all _).mp pki)
    (Signatures.new_or_meter env sig rest) (omission_of_programs env old gen hash)

end TlsAuthentication.Foundations.Origins
