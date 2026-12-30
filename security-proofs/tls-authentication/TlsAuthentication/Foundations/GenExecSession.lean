module

public import TlsAuthentication.Foundations.GenExecCompare
public import TlsAuthentication.Foundations.OfferSession
import all TlsAuthentication.Foundations.SessionGeneralExchange
import all TlsAuthentication.Foundations.Capture
import all TlsAuthentication.Targets.Client
import all TlsAuthentication.Targets.Game

/-!
# Classifying the session event on a linked generator observation

The two real-side witnesses describe the same execution and capture.
Keep the actual ideal-side observation, including its setup and release
count, in both branches that still use the generator comparison.
-/

namespace TlsAuthentication.Foundations.Generator.Machine
open Targets Composition Experiment Circuit Spec.TlsConn Recorder.Progress Origins
open SessionProduct (project law Draw)

variable {Ω S : Type} {d : Deployment Ω S} {plan : ServicePlan S}
  {en : Enrollment Ω} {q : Resources} {a : d.Attacker} {u : Ω}

@[expose] public def Digest (d : Deployment Ω S) (q : Resources) (a : d.Attacker) (u : Ω) : Prop :=
  ServiceMass.Required d q a u ∧
  ∃ view last t b w left right,
    execute (spec d.address) (d.game.sample a u).input = .done view ∧
    Captured (Recorder.instrument Recorder.actual) d.address (d.game.sample a u) view last t b w ∧
    DigestHit b left right

@[expose] public def Remainder (d : Deployment Ω S) (plan : ServicePlan S) (en : Enrollment Ω)
    (q : Resources) (a : d.Attacker) (x : Draw Ω) : Prop :=
  ∃ u xs right view last t b w,
    d.law.support u ∧ ServiceMass.Required d q a u ∧
    Provided d plan en q (project x) (tape x) right ∧
    ReplayInput.Same (Generator.sent d plan en u xs) right ∧
    execute (spec d.address) (d.game.sample a u).input = .done view ∧
    Captured (Recorder.instrument Recorder.actual) d.address (d.game.sample a u) view last t b w ∧
    Divergence (d.game.publicInput u) (d.game.log a u view) last b w ∧
    xs.map event <+: t ∧ xs.map Prod.fst = requests (d.publicInput u).cfg ∧
    ∃ op peer c, Signed (d.game.log a u view) op peer c ∧
      op.key = w.key ∧ op.sid < plan.slots ∧
      (NewShare (d.publicInput u).cfg b t ∨
        (ChangedFinished w peer ∧ Paired d q x op.sid b w peer))

private theorem required_capture {view : Observation} {last : Spec.TlsConn.State}
    {t : Trace} {b : Wire} {w : Flight} (required : ServiceMass.Required d q a u)
    (done : execute (spec d.address) (d.game.sample a u).input = .done view)
    (cap : Captured (Recorder.instrument Recorder.actual) d.address (d.game.sample a u)
      view last t b w) :
    Divergence (d.game.publicInput u) (d.game.log a u view) last b w := by
  obtain ⟨_,_,run,_,_,_,_,_,_,other,div⟩ := required
  obtain rfl := Spec.Partial.done.inj (done.symm.trans run)
  obtain ⟨rfl,rfl,rfl,rfl⟩ := cap.unique other
  exact div

public theorem classify (env : Conditional.Environment d plan en q)
    {k : Nat} {x : Draw Ω} (hx : (law d.law q k).support x)
    (hit : Linked d plan en q a (ServiceMass.Required d q a) (project x) (tape x)) :
    ShareCases.Mismatch d plan project tape x ∨
      Linked d plan en q a (Digest d q a) (project x) (tape x) ∨
      Remainder d plan en q a x := by
  obtain ⟨_,right,⟨u,xs,hu,required,offer,rfl⟩,provided,same⟩ := hit
  have original := offer
  obtain ⟨within,view,last,t,b,w,done,cap,pref,demand⟩ := offer
  have div := required_capture required done cap
  have exactInput := same
  have retained := provided
  obtain ⟨_,_,eq⟩ := provided
  rw [eq] at exactInput
  obtain ⟨op,peer,c,signed,key,lt,cases⟩ :=
    selected_offer hx env hu within done cap div pref demand exactInput
  rcases cases with digest | other
  · refine .inr (.inl ⟨_,right,⟨u,xs,hu,⟨required,?_⟩,original,rfl⟩,retained,same⟩)
    · rcases digest with first | second | third
      · exact ⟨view,last,t,b,w,_,_,done,cap,first⟩
      · exact ⟨view,last,t,b,w,_,_,done,cap,second⟩
      exact ⟨view,last,t,b,w,_,_,done,cap,third⟩
  by_cases mismatch : ShareCases.Mismatch d plan project tape x
  · exact .inl mismatch
  refine .inr (.inr ⟨u,xs,right,view,last,t,b,w,hu,required,retained,same,done,cap,div,
    pref,demand,op,peer,c,signed,key,lt,other.imp_right (fun h => h.resolve_left mismatch)⟩)

end TlsAuthentication.Foundations.Generator.Machine
