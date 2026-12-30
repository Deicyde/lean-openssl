module

public import TlsAuthentication.Foundations.DriverSession
public import TlsAuthentication.Foundations.DriverRetry
public import TlsAuthentication.Foundations.DriverKey
public import TlsAuthentication.Foundations.DriverCanonicalLog
import all TlsAuthentication.Foundations.DriverClear
import all TlsAuthentication.Foundations.DriverKey
import all TlsAuthentication.Foundations.DriverSession
import all TlsAuthentication.Foundations.DriverProtected
import all TlsAuthentication.Foundations.SignObsExecute
import all TlsAuthentication.Foundations.SignGeneralDialogue
import all TlsAuthentication.Foundations.SignGeneralScript
import all TlsAuthentication.Foundations.SignGeneralPolicy
import all TlsAuthentication.Targets.Game
import all TlsAuthentication.Targets.Adversary
import all TlsAuthentication.Experiment
import all TlsAuthentication.Composition
import all Spec
import all tls.Connection.State
import all tls.Connection
import all HostComp
import all Partial

/-! # Extracting the accepted payload without a runtime recorder

The checks in this file relate the original proof-level capture to a
function of just the simulated API log, client events and setup inputs.
The observation passed to this function has no server history.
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


open Spec.Tlsext Recorder.Progress
public abbrev Accepted := Key × Bytes × Handshake

@[expose] public def discover (addr : Vector UInt8 4) (host : Spec.Host) (st : Spec.TlsConn.State)
    (cfg : Config) (v : Observation) : Option Accepted := do
  let key ← eventKey v
  let (retry,server) ← serverMessages v
  let offer ← effective addr host st v.log cfg retry
  let (msg,signature) ← acceptedMessage v offer server
  return (key,msg,signature)

public theorem discover_eq {addr : Vector UInt8 4} {host : Spec.Host} {st last : Spec.TlsConn.State}
    {r : Recorder} {sample : Sample} {t : Trace} {b : Wire} {w : Flight}
    (cap : Captured r addr sample x last t b w) (bio : b.FromBIO x last w)
    (logged : Logged r addr host 0 st x.log last t)
    (limit : firstHelloSize sample.config ≤ Spec.Tlsrecord.maxPlaintextLength) :
    discover addr host st sample.config x =
      some (w.key,Experiment.signedBytes w,w.signature.toHandshake) := by
  obtain ⟨offer,tail,built,body⟩ := accepted_message cap bio
  simp only [discover,event_key cap,server_messages cap bio,
    effective_offer logged limit built,body,Option.bind_eq_bind,Option.bind_some]
  rfl

public theorem no_history (addr : Vector UInt8 4) (host : Spec.Host) (st : Spec.TlsConn.State)
    (cfg : Config) (x : Observation) :
    discover addr host st cfg ⟨x.log,none,x.events⟩ = discover addr host st cfg x := by
  rfl

public theorem full_run (env : Conditional.Environment d plan en q)
    (hw : d.law.support ω) (adv : advice d plan ω = z)
    (done : execute (spec d.address) (canonical d a z ω).input = .done x) :
    ∃ m : Oracle.Move,
      runPublic d.address d.limits plan a.val z.1 z.2 (d.publicInput ω) a.val.length
        (feed d plan a ω x a.val.length) = .done ⟨x.log,m,x.events⟩ := by
  obtain ⟨v,ok,_,_,full⟩ := executed env hw adv done a.val.length
  have len := calls_length (plan := plan) a ω x
  unfold calls at len
  simp only [List.length_append,List.length_replicate] at len
  have logs := full (by omega)
  obtain ⟨_,left⟩ := execute_iff.mp ok
  obtain ⟨_,right⟩ := execute_iff.mp done
  obtain ⟨s,last,init,hist,events⟩ := run_iff.mp left
  obtain ⟨s',last',init',hist',events'⟩ := run_iff.mp right
  rw [logs] at hist
  have eq : s = s' := Spec.Partial.done.inj (init.symm.trans init')
  subst s'
  have same := hist.unique hist'
  subst last'
  have ev : v.events = x.events := events.symm.trans events'
  refine ⟨v.world,ok.trans ?_⟩
  rw [← logs,← ev]


@[expose] public def capturedData (addr : Vector UInt8 4) (host : Spec.Host) (cfg : Config) :
    Spec.Partial Spec.TlsConn.State → Spec.Partial ResultView → Option Accepted
  | .done st, .done v => discover addr host st cfg ⟨v.log,none,v.events⟩
  | _, _ => none

@[expose] public def payload (addr : Vector UInt8 4) (l : Limits)
    (plan : ServicePlan S) (program : Program) (tape : Bytes) (grid : Grid l)
    (p : PublicInput) (bits : Bits) : Option Accepted :=
  let host := Authority.Stream.host l p.epoch grid
  capturedData addr host p.cfg ((setup addr p.cfg).run.run (host 0))
    (runPublic addr l plan program tape grid p program.length bits)

public theorem payload_actual (env : Conditional.Environment d plan en q)
    {last : Spec.TlsConn.State} {t : Trace} {b : Wire} {w : Flight}
    (hw : d.law.support ω) (adv : advice d plan ω = z)
    (done : execute (spec d.address) (d.game.sample a ω).input = .done x)
    (yes : (Call.connect,Result.ret 1) ∈ x.log)
    (cap : Captured (instrument actual) d.address (d.game.sample a ω) x last t b w) :
    payload d.address d.limits plan a.val z.1 z.2 (d.publicInput ω)
      (feed d plan a ω x a.val.length) =
      some (w.key,Experiment.signedBytes w,w.signature.toHandshake) := by
  obtain ⟨sent,world⟩ := (acceptance_iff (p := (d.game.sample a ω).schedule) (past := [])
    (execute_iff.mp done).1).mpr yes
  have bio := (actual_recording d env.clock env.framing).records a ω x sent last t b w
    hw done world cap
  obtain ⟨st,setupEq,logged⟩ := canonical_logged env hw adv done cap
  obtain ⟨m,view⟩ := full_run env hw adv (reference env hw adv done cap).1
  change capturedData d.address (canonical d a z ω).host (d.publicInput ω).cfg
    ((setup d.address (d.publicInput ω).cfg).run.run ((canonical d a z ω).host 0))
    (runPublic d.address d.limits plan a.val z.1 z.2 (d.publicInput ω) a.val.length
      (feed d plan a ω x a.val.length)) = _
  rw [setupEq,view,capturedData,no_history _ _ _ _ x]
  exact discover_eq cap bio logged (env.framing ω hw)

end TlsAuthentication.Foundations.Signatures.Order.Observed
