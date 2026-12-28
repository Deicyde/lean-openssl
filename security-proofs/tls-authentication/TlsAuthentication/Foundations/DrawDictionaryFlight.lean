module

public import TlsAuthentication.Foundations.DrawDictionary
import all TlsAuthentication.Targets.Client
import all TlsAuthentication.Targets.Game
import all tls.Connection.State
import all Spec

/-!
# Compiling a detector from the support of a captured event

There is one table for the entire network program. A row contains only
the auxiliary input and the public nonce. The ideal bound can be proved
separately after fixing the public input, credentials and service coins.
-/

namespace TlsAuthentication.Foundations.Generator.Dictionary
open Targets Composition Experiment Circuit Spec.TlsConn Origins
open Targets.Recorder (instrument actual)
open scoped Classical

public abbrev Predicate := PublicInput → History → Spec.TlsConn.State → Wire → Flight → Prop

variable {Ω S : Type} {d : Deployment Ω S} {plan : ServicePlan S} {en : Enrollment Ω}
  {q : Resources} {a : d.Attacker} {T : Predicate} {e : Advantages} {ω : Ω}

@[expose] public def Occurs (d : Deployment Ω S) (a : d.Attacker) (ω : Ω) (bs : Bytes) : Prop :=
  ∃ view last t b w,
    Composition.execute (spec d.address) (d.game.sample a ω).input = .done view ∧
    Captured (instrument actual) d.address (d.game.sample a ω) view last t b w ∧ firstRandom b = bs

@[expose] public noncomputable def nonce (d : Deployment Ω S) (a : d.Attacker) (ω : Ω) : Bytes :=
  if h : ∃ bs, Occurs d a ω bs then h.choose else []

private theorem chosen (env : Conditional.Environment d plan en q) (hw : d.law.support ω)
    {bs : Bytes} (h : Occurs d a ω bs) : nonce d a ω = bs := by
  have ex : ∃ out, Occurs d a ω out := ⟨bs,h⟩
  rw [nonce,dite_eq_left ex]
  obtain ⟨v,last,t,b,w,run,cap,rfl⟩ := h
  obtain ⟨v',last',t',b',w',run',cap',eq⟩ := ex.choose_spec
  rw [run] at run'
  cases run'
  obtain ⟨_,_,same,_⟩ := (Recorder.actual_recording d env.clock env.framing).unique
    a ω v last t b w last' t' b' w' hw cap cap'
  exact eq.symm.trans (congrArg firstRandom same.symm)

@[expose] public def Hit (d : Deployment Ω S) (q : Resources) (a : d.Attacker)
    (T : Predicate) (ω : Ω) : Prop :=
  ¬ Meter.Overrun d q.draws a ω ∧ d.game.AtFlight (instrument actual) a T ω

@[expose] public noncomputable def inputs (d : Deployment Ω S) (plan : ServicePlan S)
    (en : Enrollment Ω) (q : Resources) (a : d.Attacker) (T : Predicate) : List Bits :=
  Oracle.Packed.keys d.law
    (fun u => Probe.aux d plan en u ++ true :: octets (nonce d a u)) (Hit d q a T)

@[expose] public def Possible (d : Deployment Ω S) (plan : ServicePlan S)
    (q : Resources) (a : d.Attacker) (T : Predicate) (ω : Ω) (bs : Bytes) : Prop :=
  ∃ u, d.law.support u ∧ Hit d q a T u ∧ d.publicInput ω = d.publicInput u ∧
    d.server.credential (d.initial ω) = d.server.credential (d.initial u) ∧
    serviceTape d plan ω = serviceTape d plan u ∧ Occurs d a u bs

private theorem represented (env : Conditional.Environment d plan en q)
    (hu : d.law.support ω) (hit : Hit d q a T ω) :
    Occurs d a ω (nonce d a ω) ∧ (nonce d a ω).length = 32 := by
  obtain ⟨_,v,run,_,_,last,t,b,w,cap,_⟩ := hit
  have seen : Occurs d a ω (firstRandom b) := ⟨v,last,t,b,w,run,cap,rfl⟩
  rw [chosen env hu seen]
  exact ⟨seen,firstRandom_length cap⟩

public theorem accepts_real (env : Conditional.Environment d plan en q) :
    CoversFlight d plan en q (instrument actual) a T
      (reads (final q (inputs d plan en q a T))) := by
  intro ω hw good v run ok fresh last t b w cap hit
  apply (accept _).mpr
  refine ⟨_,(Oracle.Packed.mem_keys _ _ _).mpr
    ⟨ω,hw,rfl,good,v,run,ok,fresh,last,t,b,w,cap,hit⟩,?_⟩
  have same := chosen env hw (a := a) (bs := firstRandom b) ⟨v,last,t,b,w,run,cap,rfl⟩
  rw [same]
  exact fun _ _ => rfl

public theorem rejects_failure (env : Conditional.Environment d plan en q)
    (hw : d.law.support ω) :
    ¬ Oracle.guess (Oracle.eval (final q (inputs d plan en q a T))
      (Probe.aux d plan en ω ++ [false])) := by
  intro yes
  obtain ⟨key,mem,eq⟩ := (accept _).mp yes
  obtain ⟨u,hu,rfl,hit⟩ := (Oracle.Packed.mem_keys _ _ _).mp mem
  have no := (decode env hw hu (by decide : [false].length ≤ 270)
    (success_length (represented env hu hit).2) eq).2.2.2
  exact Bool.false_ne_true (no 0)

public theorem accepts_ideal (env : Conditional.Environment d plan en q)
    (hw : d.law.support ω) {bs : Bytes} (len : bs.length = 32)
    (yes : reads (final q (inputs d plan en q a T)) (Probe.aux d plan en ω) bs) :
    Possible d plan q a T ω bs := by
  obtain ⟨key,mem,eq⟩ := (accept _).mp yes
  obtain ⟨u,hu,rfl,hit⟩ := (Oracle.Packed.mem_keys _ _ _).mp mem
  obtain ⟨seen,sized⟩ := represented env hu hit
  obtain ⟨pub,keys,svc,tail⟩ := decode env hw hu (success_length len) (success_length sized) eq
  exact ⟨u,hu,hit,pub,keys,svc,by rw [nonce_eq tail]; exact seen⟩

/-- The two numerical tests are separate. Work uses the total number of
distinct encoded rows. Ideal nonce counts can differ between service inputs. -/
public theorem counted (env : Conditional.Environment d plan en q)
    (cost : price q (inputs d plan en q a T).length ≤ q.work)
    (paid : ∀ ω, d.law.support ω →
      TwoSlices (q.limits 1) e.hash (Possible d plan q a T ω)) :
    Counted d plan en q e (instrument actual) a T (e.generator + 2 * e.hash) := by
  refine .inr ⟨Rat.le_refl,_,eligible env.cost cost,fun _ hw => rejects_failure env hw,?_,
    accepts_real env⟩
  intro ω hw
  obtain ⟨A,B,left,right,both⟩ := paid ω hw
  exact ⟨A,B,left,right,fun bs len hit => both bs len (accepts_ideal env hw len hit)⟩

end TlsAuthentication.Foundations.Generator.Dictionary
