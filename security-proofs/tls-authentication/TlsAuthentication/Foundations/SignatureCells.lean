module

public import TlsAuthentication.Foundations.SignatureSelection
public import TlsAuthentication.Foundations.SignatureZero
public import TlsAuthentication.Calibration
import all TlsAuthentication.Foundations.SignatureZero
import all TlsAuthentication.Foundations.SampledSignature

/-!
# Which signature events require an adaptive simulation?

A contributing sample must be fresh, be within the meter, and use an
authorized key with no previous signature on the accepted message.
In particular no transcript binding condition is used. The same estimate
can be used when the client omits a ServerHello from its signed input.
-/

namespace TlsAuthentication.Foundations.Signatures
open Targets Composition Experiment Circuit

variable {Ω S : Type} {d : Deployment Ω S} {plan : ServicePlan S}
  {en : Enrollment Ω} {q : Resources} {r : Recorder} {ε : Rat}

@[expose] public def Required (d : Deployment Ω S) (r : Recorder) (q : Resources)
    (a : d.Attacker) (ω : Ω) : Prop :=
  ¬ Meter.Overrun d q.draws a ω ∧
    d.game.AtFlight r a (fun p h _ _ w => p.Allows p.cfg.host w.key ∧ ¬ Prior h w) ω

@[expose] public def Cell (d : Deployment Ω S) (plan : ServicePlan S) (r : Recorder)
    (q : Resources) (a : d.Attacker) (z : Advice d) (ω : Ω) : Prop :=
  advice d plan ω = z ∧ Required d r q a ω

@[expose] public noncomputable def rows (d : Deployment Ω S) (plan : ServicePlan S)
    (r : Recorder) (q : Resources) (a : d.Attacker) (z : Advice d) : List Bits :=
  publicRows d (Cell d plan r q a z)

@[expose] public def Wins (d : Deployment Ω S) (plan : ServicePlan S)
    (p : Oracle.Player) (ω : Ω) : Prop :=
  Win d.server (d.initial ω) (d.publicInput ω) (plan.signCoins (d.initial ω)) plan.slots p

public theorem game_nonnegative (env : Conditional.Environment d plan en q)
    (game : SignatureSecurity d.game plan.signCoins plan.slots (q.limits d.limits.rounds) ε) :
    0 ≤ ε := by
  let m : Oracle.Move := ⟨0,0,[],[]⟩
  have pay := game _ (Oracle.CopyMove.eligible q.endpoint m (by decide) (by decide) (copy_price env))
  exact Rat.le_trans (d.law.probability_bounds _).1 pay

public theorem cell_mem {a : d.Attacker} {z : Advice d} {ω : Ω} (hw : d.law.support ω)
    (hit : Cell d plan r q a z ω) :
    initialBits (d.publicInput ω) ∈ rows d plan r q a z :=
  (Oracle.Packed.mem_keys d.law (fun v => initialBits (d.publicInput v))
    (Cell d plan r q a z) (k := initialBits (d.publicInput ω))).mpr ⟨ω,hw,rfl,hit⟩

public theorem sparse_cell (env : Conditional.Environment d plan en q)
    (r : Recorder) (a : d.Attacker) (z : Advice d)
    (price : tableWork q (rows d plan r q a z).length ≤ q.work) :
    ∃ p, Oracle.Eligible (q.limits d.limits.rounds) p ∧
      ∀ ω, d.law.support ω → Cell d plan r q a z ω → Wins d plan p ω := by
  obtain ⟨p,ok,cover⟩ := finite_selection env r a (Cell d plan r q a z) (by
    rintro ω _ ⟨_,_,view,done,success,fresh,last,t,b,w,cap,grant,_⟩
    exact ⟨view,done,success,fresh,last,t,b,w,cap,grant⟩)
  exact ⟨p,⟨Nat.le_trans ok.1 (Nat.zero_le _),Nat.le_trans ok.2 price⟩,cover⟩

public theorem ordinary_cell (sim : SampledSimulation d plan q r)
    (a : d.Attacker) (z : Advice d) :
    ∃ p, Oracle.Eligible (q.limits d.limits.rounds) p ∧
      ∀ ω, d.law.support ω → Cell d plan r q a z ω → Wins d plan p ω := by
  obtain ⟨p,eligible,ok⟩ := sim a z
  refine ⟨p,eligible,?_⟩
  rintro ω hw ⟨fixed,within,v,run,yes,fresh,last,t,b,w,cap,allowed,new⟩
  exact win_of_capture (d := d) (plan := plan) (a := a) (ω := ω) cap fresh allowed new
    (ok ω hw fixed within v run yes last t b w cap allowed)

/-- A fixed player sees the same initial bits and query behavior on
samples with the same enrollment seed and in-range signing tapes. -/
public theorem wins_fixed (reg : Registered d en) (p : Oracle.Player)
    {u v : Ω} (hu : d.law.support u) (hv : d.law.support v)
    (same : (en.seed u, signingTapes d plan u) = (en.seed v, signingTapes d plan v)) :
    Wins d plan p u ↔ Wins d plan p v := by
  obtain ⟨seed,tapes⟩ := Prod.mk.inj same
  exact win_congr reg hu hv seed (entry tapes) p

/-- The numerical threshold is for the compiler's estimate at the example
resources and maximal packet lengths. Smaller circuits may exist. -/
public theorem table_threshold :
    tableWork Calibration.resources 7737624 ≤ Calibration.resources.work ∧
      Calibration.resources.work < tableWork Calibration.resources 7737625 := by
  decide +kernel

end TlsAuthentication.Foundations.Signatures
