module

public import TlsAuthentication.Foundations.GenExecOffer
public import TlsAuthentication.Foundations.GenExecNonce
public import TlsAuthentication.Foundations.CaExecRun
import all TlsAuthentication.Foundations.GeneratorProbeWire
import all TlsAuthentication.Foundations.DrawReplay
import all TlsAuthentication.Foundations.DrawDemand
import all TlsAuthentication.Foundations.ReplayInputBits
import all TlsAuthentication.Targets.Game
import all TlsAuthentication.Targets.Adversary
import all TlsAuthentication.Experiment
import all TlsAuthentication.Composition
import all Spec

/-!
# The client-facing plan reconstructed from the generator observation

The network program starts with the published input. Corruptions and
service requests are interpreted with credentials and service coins
from the auxiliary data. The interpreter takes no setup or host grid,
and returns no service history. Its branch theorem needs only a
successful execution and the correct request schedule.
-/

namespace TlsAuthentication.Foundations.Generator.Machine
open Targets Circuit Composition Experiment Spec.TlsConn Recorder.Progress
open Authority.Machine (Signer simulatePlan simulate_path parts_eq)

variable {Ω S : Type} {d : Deployment Ω S} {plan : ServicePlan S} {en : Enrollment Ω}
  {q : Resources} {u v : Ω} {xs : List Reply} {n : Nat} {bs : Bytes} {a : d.Attacker}
  {view : Observation}

@[expose] public def offerPlan (plan : ServicePlan S) (sign : Signer)
    (program : Program) (width : Nat) (bits : Bits) :
    Option (Composition.Plan Call Result World) := do
  let (p,cred,tape,_) ← unpack bits
  let sc := Circuit.run p program (initialBits p)
  return simulatePlan plan sign p cred tape width sc (fun _ => {})

public theorem plan_sent (env : Conditional.Environment d plan en q)
    (hu : d.law.support u)
    (done : execute (spec d.address) (d.game.sample a u).input = .done view)
    (demand : xs.map Prod.fst = requests (d.publicInput u).cfg) :
    ∃ p, offerPlan plan d.server.sign a.val en.signWidth (Generator.sent d plan en u xs) =
      some p ∧ Composition.Branch p view.log none := by
  have path := (execute_iff.mp done).1
  obtain ⟨profile,slots⟩ := env.server.initial u hu
  have replay := simulate_path env.server (d.game.script a u) (env.registry.handles u hu).1
    profile (fun _ hi => parts_eq env.coins hu hi) (pending := []) (prior := []) path
  rw [funext slots] at replay
  rw [offerPlan,unpack_sent env hu demand]
  exact ⟨_,rfl,replay⟩

/-- A match in the zero-filled wire model gives identical decoded data,
including credentials, the service tape and every generator reply. -/
public theorem match_unpack (env : Conditional.Environment d plan en q)
    (hu : d.law.support u) (hv : d.law.support v)
    (demand : xs.map Prod.fst = requests (d.publicInput u).cfg)
    (same : ReplayInput.Same (Generator.sent d plan en u xs) (supplied d plan en v n bs)) :
    unpack (Generator.sent d plan en u xs) = unpack (supplied d plan en v n bs) := by
  have count := match_count env hu hv demand same
  obtain ⟨pub,tape,draws⟩ := decode_offer env hu hv demand same
  simp only [Generator.sent,supplied,Probe.aux,List.append_assoc] at same
  obtain ⟨_,cred,_⟩ := env.registry.replay_prefix hu hv same
  have eq : xs.map event = (idealReplies (d.publicInput v) bs).map event := by
    rw [idealReplies,List.map_map]
    exact draws
  have repliesEq := congrArg replies eq
  rw [replies_event,replies_event] at repliesEq
  rw [unpack_sent env hu demand,unpack_supplied env hv,ite_eq_left count,pub,cred,tape,repliesEq]

public theorem match_plan (env : Conditional.Environment d plan en q)
    (hu : d.law.support u) (hv : d.law.support v)
    (demand : xs.map Prod.fst = requests (d.publicInput u).cfg)
    (same : ReplayInput.Same (Generator.sent d plan en u xs) (supplied d plan en v n bs))
    (sign : Signer) (program : Program) (width : Nat) :
    offerPlan plan sign program width (Generator.sent d plan en u xs) =
      offerPlan plan sign program width (supplied d plan en v n bs) := by
  unfold offerPlan
  rw [match_unpack env hu hv demand same]

public theorem plan_supplied (env : Conditional.Environment d plan en q)
    (hu : d.law.support u) (hv : d.law.support v)
    (done : execute (spec d.address) (d.game.sample a u).input = .done view)
    (demand : xs.map Prod.fst = requests (d.publicInput u).cfg)
    (same : ReplayInput.Same (Generator.sent d plan en u xs) (supplied d plan en v n bs)) :
    ∃ p, offerPlan plan d.server.sign a.val en.signWidth (supplied d plan en v n bs) =
      some p ∧ Composition.Branch p view.log none := by
  rw [←match_plan env hu hv demand same]
  exact plan_sent env hu done demand

end TlsAuthentication.Foundations.Generator.Machine
