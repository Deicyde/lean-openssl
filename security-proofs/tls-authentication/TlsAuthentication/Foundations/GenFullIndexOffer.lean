module

public import TlsAuthentication.Foundations.GenFullIndexOfferPath
public import TlsAuthentication.Foundations.GenExecRows
import all TlsAuthentication.Foundations.CaptureRun
import all TlsAuthentication.Foundations.CaptureProof
import all TlsAuthentication.Foundations.AnnotateLimit
import all TlsAuthentication.Targets.Client
import all TlsAuthentication.Targets.Game
import all Spec
import all tls.Connection.State
import all tls.Connection
import all HostComp
import all Partial

/-! # The first host read agrees with the original first-connect selector
whenever the initial offer itself needs fresh randomness. -/

namespace TlsAuthentication.Foundations.Generator.Machine
open Targets Composition Experiment Spec.TlsConn Recorder.Progress

variable {Ω S : Type} {d : Deployment Ω S} {plan : ServicePlan S} {en : Enrollment Ω}
  {q : Resources} {a : d.Attacker} {u : Ω} {xs : List Reply} {g : Rng}

public theorem firstIndex_offer (env : Conditional.Environment d plan en q)
    (hu : d.law.support u) (off : Offered d q a u xs) (start : Started d u g)
    (positive : 0 < firstUse ⟨d.address,(d.publicInput u).epoch⟩ g (offerRow 1 xs)) :
    firstIndex d en a (en.seed u) (d.initial u) (setupRow d u) =
      indexFor d en a (en.seed u) (d.initial u) := by
  obtain ⟨_,view,last,t,b,w,done,cap,pref,demand⟩ := off
  obtain ⟨_,connected,⟨s,init,logged⟩,_,_,run,_⟩ := cap
  have clock (i : Nat) : d.host u i .clock 0 / 10^9 = (d.publicInput u).epoch :=
    env.clock u hu i 0
  have setup := Generator.setup_rng init
  change (Rng.setup ⟨d.address,d.host u 0 .clock 0 / 10^9⟩ (d.publicInput u).cfg).run.run
    (d.host u 0) = .done s.rng at setup
  rw [clock] at setup
  have same : g = s.rng := Spec.Partial.done.inj ((show
    (Rng.setup ⟨d.address,(d.publicInput u).epoch⟩ (d.publicInput u).cfg).run.run (d.host u 0) =
      .done g from start).symm.trans setup)
  rw [same] at positive
  have cmds := Bridge.schedule_calls (p := (d.game.sample a u).schedule)
    (past := []) (execute_iff.mp done).1
  have posXs : xs ≠ [] := by rintro rfl; cases demand
  rw [firstIndex_eq env a hu init,index_eq env.registry hu]
  obtain ⟨rng,rfl⟩ := Recorder.started (x := d.game.sample a u) init
  exact Recorder.locate_offer_read clock (execute_iff.mp done).1 cmds
    (d.game.sample a u).config rfl rfl connected logged run posXs positive pref

end TlsAuthentication.Foundations.Generator.Machine
