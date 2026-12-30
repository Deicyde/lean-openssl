module

public import TlsAuthentication.Foundations.SignGatesPath
public import TlsAuthentication.Foundations.SignObsExecute
import all TlsAuthentication.Foundations.SignObsExecute
import all TlsAuthentication.Foundations.AuthGeneralUniform
import all TlsAuthentication.Foundations.AuthGeneralTransfer
import all TlsAuthentication.Foundations.SignSynthesisRound
import all TlsAuthentication.Foundations.SignGeneralWires
import all TlsAuthentication.Foundations.SignGeneralDialogue
import all TlsAuthentication.Foundations.SignGeneralScript
import all TlsAuthentication.Foundations.SignGeneralPolicy
import all TlsAuthentication.Foundations.Randomness
import all TlsAuthentication.Targets.Game
import all TlsAuthentication.Targets.Adversary
import all TlsAuthentication.Experiment
import all TlsAuthentication.Composition
import all Spec
import all tls.Connection.State
import all tls.Connection
import all HostComp
import all Partial

/-! # Executing the signing prefix with fixed public circuits on every supported sample -/

namespace TlsAuthentication.Foundations.Signatures.Order.Observed
open Targets Circuit Authority.Lookup BitsTest
open Online (Supported live needed)

open Composition Experiment Targets.Recorder Spec.TlsConn Service
variable {Ω S A : Type} {g : Game Ω S A} {plan : ServicePlan S} {s : S}
  {p : PublicInput} {tape : Bytes} {pending : History} {prior : List ServerSend}
  {xs : List (Call × Result)} {world : World}
  {d : Deployment Ω S} {a : d.Attacker} {z : Advice d} {en : Enrollment Ω}
  {q : Resources} {ω : Ω} {x : Observation}


open Authority.Machine
variable {codes : Components}

@[expose] public def runComponents (addr : Vector UInt8 4) (l : Limits)
    (codes : Components) (slots : Nat) (program : Program) (tape : Bytes) (grid : Grid l)
    (p : PublicInput) (n : Nat) (bits : Bits) :=
  let program := Circuit.run p program (initialBits p)
  let prog := questionPlan (publicStep codes slots p) p tape program (fun _ => {}) n (bits.drop (initialBits p).length)
  execute (spec addr) ⟨p.cfg,Authority.Stream.host l p.epoch grid,prog⟩

public theorem executed_components (env : Conditional.Environment d plan en q)
    (ex : Responds codes.exchange) (routes : RoutesAtVisits d plan codes)
    (hw : d.law.support ω) (adv : advice d plan ω = z)
    (done : execute (spec d.address) (canonical d a z ω).input = .done x) (n : Nat) :
    ∃ v : ResultView,
      runComponents d.address d.limits codes plan.slots a.val z.1 z.2 (d.publicInput ω) n
        (feed d plan a ω x n) = .done v ∧
      v.log <+: x.log ∧
      Source.Same (d.publicInput ω) v.world (nextMove (actualRows d plan a ω x) idle n) ∧
      ((actualRows d plan a ω x).length ≤ n → v.log = x.log) := by
  obtain ⟨branch,run⟩ := execute_iff.mp done
  obtain ⟨st,last,setup,played,_⟩ := run_iff.mp run
  obtain ⟨profile,start⟩ := env.server.initial ω hw
  have fixed : ∀ i, i < plan.slots → ServiceRun.chunk z.1 i =
      d.server.ephemeral (d.initial ω) i := by
    rw [← adv]
    exact fun _ hi => ServiceRun.chunk_eq env.coins hw hi
  obtain ⟨tail,eq⟩ := padded (rs := actualRows d plan a ω x) (n := n)
    (k := a.val.length - (actualRows d plan a ω x).length)
  obtain ⟨ys,m,matchPath,sub,same,full⟩ := question_matches ex env.server (d.game.script a ω)
    (env.registry.handles ω hw).1 profile fixed
    (pending := []) (prior := []) branch
    (fun i hi => (env.coins.lengths ω hw i hi).1) (by
      rw [funext start]
      exact routes ω hw a x) n tail
  obtain ⟨endState,short⟩ := take_play played sub
  refine ⟨⟨ys,m,(spec d.address).extractEvents endState⟩,?_,sub,same,full⟩
  rw [runComponents,feed,List.drop_left]
  change replies (calls d plan a ω x) n = _ at eq
  rw [eq]
  apply execute_iff.mpr
  rw [funext start] at matchPath
  exact ⟨matchPath,run_iff.mpr ⟨st,endState,setup,short,rfl⟩⟩

end TlsAuthentication.Foundations.Signatures.Order.Observed
