module

public import TlsAuthentication.Foundations.GenFullIndexOffer
public import TlsAuthentication.Foundations.GenFullGrid
import all TlsAuthentication.Foundations.SeenHost
import all TlsAuthentication.Foundations.OfferReplay
import all TlsAuthentication.Targets.Client
import all TlsAuthentication.Targets.Game
import all TlsAuthentication.Targets.Environment
import all Spec
import all tls.Random
import all tls.Connection.State
import all tls.Connection
import all HostComp
import all Partial

/-! # Choose the destination row before reading any post-setup bytes -/

namespace TlsAuthentication.Foundations.Generator.Machine
open Targets Composition Experiment Circuit Spec.TlsConn Spec.TlsClient Recorder.Progress
open ServiceMass (Required)

variable {Ω S : Type} {d : Deployment Ω S} {plan : ServicePlan S} {en : Enrollment Ω}
  {q : Resources} {u v : Ω} {a : d.Attacker} {g : Rng} {xs ys : List Reply}
  {view : Observation} {last : Spec.TlsConn.State} {t : Trace} {b : Wire} {w : Flight}

attribute [local irreducible] Rng.setup Rng.draw Test Oracle.eval query

private theorem firstUse_tickets (env : Env) (g : Rng) (xs : List Reply) :
    firstUse env g ((xs.map Prod.fst).map ticket) = firstUse env g (offerRow 1 xs) := by
  induction xs generalizing g with
  | nil => rfl
  | cons x xs ih =>
    change firstUse env g (⟨1,x.1.1,x.1.2,[]⟩ :: _) =
      firstUse env g (⟨1,x.1.1,x.1.2,x.2⟩ :: offerRow 1 xs)
    rw [firstUse,firstUse]
    dsimp only
    split
    · exact ih _
    · rfl

@[expose] public def chooseRow (env : Env) (cfg : Config) :
    Spec.Partial Spec.TlsConn.State → Nat
  | .done s => if firstUse env s.rng (schedule cfg) = 0 then 2 else 1
  | .loops => 0

@[expose] public def destination (d : Deployment Ω S) (en : Enrollment Ω)
    (seed : Bytes) (_initial : S) (row : Fin d.limits.bytesPerPart → UInt8) : Nat :=
  let p := (en.generate seed).1
  chooseRow ⟨d.address,p.epoch⟩ p.cfg ((setup d.address p.cfg).run.run (rowHost p.epoch row))

public theorem destination_eq (env : Conditional.Environment d plan en q)
    (hu : d.law.support u) (off : Offered d q a u xs) (start : Started d u g) :
    destination d en (en.seed u) (d.initial u) (setupRow d u) =
      if firstUse ⟨d.address,(d.publicInput u).epoch⟩ g (offerRow 1 xs) = 0 then 2 else 1 := by
  obtain ⟨_,_,_,_,_,_,_,cap,_,demand⟩ := off
  obtain ⟨_,_,⟨s,init,_⟩,_⟩ := cap
  change (setup d.address (d.publicInput u).cfg).run.run (d.host u 0) = .done s at init
  have rng := Generator.setup_rng init
  have clock : d.host u 0 .clock 0 / 10^9 = (d.publicInput u).epoch := env.clock u hu 0 0
  rw [clock] at rng
  have same : s.rng = g := Spec.Partial.done.inj (rng.symm.trans start)
  let copy := rowHost (d.publicInput u).epoch (setupRow d u)
  have time : d.host u 0 .clock 0 / 10^9 = copy .clock 0 / 10^9 := by
    have eq : d.host u 0 .clock 0 / 10^9 = (d.publicInput u).epoch := env.clock u hu 0 0
    rw [eq]
    exact (Nat.mul_div_cancel _ (by decide : 0 < 10^9)).symm
  have bytes (i : Nat) (hi : i < d.limits.bytesPerPart) :
      d.host u 0 .randomByte i = copy .randomByte i := by
    simp only [copy,rowHost,dite_eq_left hi,setupRow]
  obtain ⟨ok,_⟩ := ReplayHost.start_congr (b := fun _ => copy)
    (plan := (d.game.sample a u).schedule.plan []) (env.capacity a u hu) init bytes time
  unfold destination
  rw [env.registry.sampled u hu]
  dsimp only
  change (setup d.address (d.publicInput u).cfg).run.run
    (rowHost (d.publicInput u).epoch (setupRow d u)) = .done s at ok
  rw [ok,chooseRow,same,schedule,← demand,firstUse_tickets]

end TlsAuthentication.Foundations.Generator.Machine
