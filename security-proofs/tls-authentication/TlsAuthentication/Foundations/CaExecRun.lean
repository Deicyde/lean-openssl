module

public import TlsAuthentication.Foundations.CaExecPlan
public import TlsAuthentication.Foundations.CaExecBody
public import TlsAuthentication.Foundations.CaExecInput
import all TlsAuthentication.Foundations.AuthGeneralUniform
import all TlsAuthentication.Foundations.AuthGeneralTransfer
import all TlsAuthentication.Foundations.SignServiceIndex
import all TlsAuthentication.Foundations.SignServiceTrace
import all TlsAuthentication.Foundations.Service
import all TlsAuthentication.Foundations.Randomness
import all TlsAuthentication.Foundations.SampledAuthority
import all TlsAuthentication.Foundations.SignObsExecute
import all TlsAuthentication.Targets.Game
import all TlsAuthentication.Targets.Adversary
import all TlsAuthentication.Experiment
import all TlsAuthentication.Composition
import all Spec
import all tls.Connection.State
import all tls.Connection
import all HostComp
import all Partial

/-! # A certificate decoder using only the authority game's inputs

Run the pinned implementation of the client interface against a service
reconstructed from the public enrollment, service credentials and fixed
independent advice. Neither the target certificate nor a completed trace
is supplied to the reduction.
-/

namespace TlsAuthentication.Foundations.Authority.Machine
open Targets Composition Experiment Circuit Spec.TlsConn Signatures.Order
open Targets.Recorder (actual instrument)
variable {Ω S A : Type} {d : Deployment Ω S} {plan : ServicePlan S} {en : Enrollment Ω}
  {g : Game Ω S A} {p : PublicInput} {s : S} {tape : Bytes} {width : Nat}
  {q : Resources} {ω : Ω} {a : d.Attacker} {z : Advice d} {x : Observation}

@[expose] public def runClient (addr : Vector UInt8 4) (l : Limits) (plan : ServicePlan S)
    (sign : Signer) (program : Program) (width : Nat) (tape : Bytes) (grid : Observed.Grid l)
    (p : PublicInput) (cred : Key → Option Bytes) :=
  let sc := Circuit.run p program (initialBits p)
  let prog := simulatePlan plan sign p cred tape width sc (fun _ => {})
  execute (spec addr) ⟨p.cfg,Stream.host l p.epoch grid,prog⟩

public theorem run_client (env : Conditional.Environment d plan en q)
    {last : Spec.TlsConn.State} {t : Trace} {b : Wire} {w : Flight}
    (hw : d.law.support ω) (adv : advice d plan ω = z)
    (done : execute (spec d.address) (d.game.sample a ω).input = .done x)
    (cap : Captured (instrument actual) d.address (d.game.sample a ω) x last t b w) :
    runClient d.address d.limits plan d.server.sign a.val en.signWidth z.1 z.2
      (d.publicInput ω) (d.server.credential (d.initial ω)) =
      .done ⟨x.log,none,x.events⟩ := by
  subst z
  have ref := (Observed.reference env hw rfl done cap).1
  obtain ⟨path,run⟩ := execute_iff.mp ref
  obtain ⟨profile,slots⟩ := env.server.initial ω hw
  have replay := simulate_path env.server (d.game.script a ω) (env.registry.handles ω hw).1
    profile (fun _ hi => parts_eq env.coins hw hi) (pending := []) (prior := []) path
  rw [funext slots] at replay
  apply execute_iff.mpr
  refine ⟨replay,?_⟩
  obtain ⟨st,final,init,plays,events⟩ := run_iff.mp run
  exact run_iff.mpr ⟨st,final,init,plays,events⟩

@[expose] public def finish (addr : Vector UInt8 4) (host : Spec.Host) (cfg : Config) :
    Spec.Partial Spec.TlsConn.State → Spec.Partial Observation → Option Bytes
  | .done st, .done view => clientCertificate addr host st cfg view
  | _, _ => none

@[expose] public def certificate (addr : Vector UInt8 4) (l : Limits) (plan : ServicePlan S)
    (sign : Signer) (program : Program) (width : Nat) (tape : Bytes) (grid : Observed.Grid l)
    (input : Bits) : Option Bytes :=
  match readInput input with
  | none => none
  | some (p,cred) =>
    let host := Stream.host l p.epoch grid
    finish addr host p.cfg ((setup addr p.cfg).run.run (host 0))
      (runClient addr l plan sign program width tape grid p cred)

public theorem certificate_eq (env : Conditional.Environment d plan en q)
    {last : Spec.TlsConn.State} {t : Trace} {b : Wire} {w : Flight}
    (hw : d.law.support ω) (adv : advice d plan ω = z)
    (done : execute (spec d.address) (d.game.sample a ω).input = .done x)
    (yes : (Call.connect,Result.ret 1) ∈ x.log)
    (cap : Captured (instrument actual) d.address (d.game.sample a ω) x last t b w) :
    certificate d.address d.limits plan d.server.sign a.val en.signWidth z.1 z.2
      (authorityInput d.game en.book ω) = some w.certificate.body.items := by
  obtain ⟨sent,world⟩ := (acceptance_iff (p := (d.game.sample a ω).schedule) (past := [])
    (execute_iff.mp done).1).mpr yes
  have bio := (Recorder.actual_recording d env.clock env.framing).records a ω x sent last t b w
    hw done world cap
  obtain ⟨st,init,logged⟩ := Observed.canonical_logged env hw rfl done cap
  subst z
  rw [certificate,read_input_exact env hw]
  dsimp only
  have run := run_client env hw rfl done cap
  change (setup d.address (d.publicInput ω).cfg).run.run
    (Stream.host d.limits (d.publicInput ω).epoch (advice d plan ω).2 0) = .done st at init
  rw [init,run,finish,client_certificate_no_history _ _ _ _ x]
  exact client_certificate cap bio logged (env.framing ω hw)

end TlsAuthentication.Foundations.Authority.Machine
