module

public import TlsAuthentication.Foundations.SignObsBranch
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

/-! # Running the unchanged client on the public prefix

Replace the host by the fixed finite grid. The original call budget
gives a terminating execution on this replacement. Every prefix
selected by the simulator therefore also terminates.
-/

namespace TlsAuthentication.Foundations.Signatures.Order.Observed
open Targets Circuit Authority.Lookup BitsTest
open Online (Supported live needed)

open Composition Experiment Targets.Recorder Spec.TlsConn Service
variable {Ω S A : Type} {g : Game Ω S A} {plan : ServicePlan S} {s : S}
  {p : PublicInput} {tape : Bytes} {pending : History} {prior : List ServerSend}
  {xs : List (Call × Result)} {world : World}
  {d : Deployment Ω S} {a : d.Attacker} {z : Advice d} {en : Enrollment Ω}
  {q : Resources} {ω : Ω} {x : Observation}


public abbrev Grid (l : Limits) :=
  Fin (l.rounds+1) → Fin l.bytesPerPart → UInt8

public abbrev ResultView := View Call Result Event Oracle.Move

@[expose] public def runPublic (addr : Vector UInt8 4) (l : Limits)
    (plan : ServicePlan S) (program : Program) (tape : Bytes) (grid : Grid l)
    (p : PublicInput) (n : Nat) (bits : Bits) :=
  let program := Circuit.run p program (initialBits p)
  let prog := prefixPlan plan p tape program (fun _ => {}) n (bits.drop (initialBits p).length)
  execute (spec addr) ⟨p.cfg,Authority.Stream.host l p.epoch grid,prog⟩

@[expose] public def canonical (d : Deployment Ω S) (a : d.Attacker)
    (z : Advice d) (ω : Ω) : Sample :=
  ⟨(d.publicInput ω).cfg,Authority.Stream.host d.limits (d.publicInput ω).epoch z.2,
    (d.game.sample a ω).schedule⟩

public theorem reference (env : Conditional.Environment d plan en q)
    {last : Spec.TlsConn.State} {t : Trace} {b : Wire} {w : Flight}
    (hw : d.law.support ω) (adv : advice d plan ω = z)
    (done : execute (spec d.address) (d.game.sample a ω).input = .done x)
    (cap : Captured (instrument actual) d.address (d.game.sample a ω) x last t b w) :
    execute (spec d.address) (canonical d a z ω).input = .done x ∧
    Recorder.reference d.address (canonical d a z ω) = some (t,Authority.Stream.input x) := by
  subst z
  exact Recorder.transfer (x := d.game.sample a ω) (l := d.limits) rfl rfl
    (fun k => (env.clock ω hw k 0).trans
      (Authority.Stream.clock_second d.limits (d.publicInput ω).epoch k (hostGrid d ω)).symm)
    (fun k hk j hj =>
      (Authority.Stream.grid_byte d.limits (d.publicInput ω).epoch k j (hostGrid d ω) hk hj).symm)
    (env.capacity a ω hw) done cap

private theorem take_play {addr : Vector UInt8 4} {host : Spec.Host}
    {i : Nat} {s last : (spec addr).State} {ys : List (Call × Result)}
    (played : Plays (spec addr) host i s (xs.map Prod.fst) (xs.map Prod.snd) last)
    (sub : ys <+: xs) :
    ∃ st, Plays (spec addr) host i s (ys.map Prod.fst) (ys.map Prod.snd) st := by
  obtain ⟨tail,rfl⟩ := sub
  induction ys generalizing s i with
  | nil => exact ⟨_,.nil⟩
  | cons pair ys ih =>
    cases played with
    | cons step rest =>
      obtain ⟨st,h⟩ := ih rest
      exact ⟨st,.cons step h⟩

private theorem padded {rs : List Row} {n k : Nat} :
    ∃ tail, replies (rs ++ List.replicate k skip) n = replies rs n ++ tail := by
  unfold replies
  rw [List.take_append,List.flatMap_append]
  exact ⟨_,rfl⟩

public theorem executed (env : Conditional.Environment d plan en q)
    (hw : d.law.support ω) (adv : advice d plan ω = z)
    (done : execute (spec d.address) (canonical d a z ω).input = .done x) (n : Nat) :
    ∃ v : ResultView,
      runPublic d.address d.limits plan a.val z.1 z.2 (d.publicInput ω) n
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
  obtain ⟨ys,m,matchPath,sub,same,full⟩ := prefix_matches env.server (d.game.script a ω)
    (env.registry.handles ω hw).1 profile fixed
    (pending := []) (prior := []) branch n tail
  obtain ⟨endState,short⟩ := take_play played sub
  refine ⟨⟨ys,m,(spec d.address).extractEvents endState⟩,?_,sub,same,full⟩
  rw [runPublic,feed,List.drop_left]
  change replies (calls d plan a ω x) n = _ at eq
  rw [eq]
  apply execute_iff.mpr
  rw [funext start] at matchPath
  exact ⟨matchPath,run_iff.mpr ⟨st,endState,setup,short,rfl⟩⟩

end TlsAuthentication.Foundations.Signatures.Order.Observed
