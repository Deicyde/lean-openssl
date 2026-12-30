module

public import TlsAuthentication.Foundations.SignGatesRun
public import TlsAuthentication.Foundations.SignObsOutput
import all TlsAuthentication.Foundations.DriverDecode
import all TlsAuthentication.Foundations.SignObsExecute
import all TlsAuthentication.Foundations.SignGeneralDialogue
import all TlsAuthentication.Foundations.SignGeneralScript
import all TlsAuthentication.Foundations.SignGeneralPolicy
import all TlsAuthentication.Foundations.SignSynthesisRound
import all TlsAuthentication.Foundations.SignOnline
import all TlsAuthentication.Targets.Game
import all TlsAuthentication.Targets.Adversary
import all TlsAuthentication.Experiment
import all TlsAuthentication.Composition
import all Spec
import all tls.Connection.State
import all tls.Connection
import all HostComp
import all Partial

/-! # Exact terminal signing answer with public components

At the terminal query both executions have the same complete client
log and the same events. The message decoder does not inspect the
pending signing move, so no equality of private service states is needed.
-/

namespace TlsAuthentication.Foundations.Signatures.Order.Observed
open Targets Circuit Authority.Lookup BitsTest
open Online (Supported live needed)
open Composition Experiment Targets.Recorder Spec.TlsConn Service Authority.Machine

variable {Ω S : Type} {d : Deployment Ω S} {plan : ServicePlan S} {en : Enrollment Ω}
  {q : Resources} {a : d.Attacker} {z : Advice d} {ω : Ω} {x : Observation}
  {codes : Components}

public theorem full_components (env : Conditional.Environment d plan en q)
    (ex : Responds codes.exchange) (routes : RoutesAtVisits d plan codes)
    (hw : d.law.support ω) (adv : advice d plan ω = z)
    (done : execute (spec d.address) (canonical d a z ω).input = .done x) :
    ∃ m : Oracle.Move,
      runComponents d.address d.limits codes plan.slots a.val z.1 z.2 (d.publicInput ω) a.val.length
        (feed d plan a ω x a.val.length) = .done ⟨x.log,m,x.events⟩ := by
  obtain ⟨v,ok,_,_,full⟩ := executed_components env ex routes hw adv done a.val.length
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

@[expose] public def payloadWith (addr : Vector UInt8 4) (l : Limits)
    (codes : Components) (slots : Nat) (program : Program) (tape : Bytes) (grid : Grid l)
    (p : PublicInput) (bits : Bits) : Option Accepted :=
  let host := Authority.Stream.host l p.epoch grid
  capturedData addr host p.cfg ((setup addr p.cfg).run.run (host 0))
    (runComponents addr l codes slots program tape grid p program.length bits)

public theorem payloadWith_eq (env : Conditional.Environment d plan en q)
    (ex : Responds codes.exchange) (routes : RoutesAtVisits d plan codes)
    (hw : d.law.support ω) (adv : advice d plan ω = z)
    (done : execute (spec d.address) (canonical d a z ω).input = .done x) :
    payloadWith d.address d.limits codes plan.slots a.val z.1 z.2 (d.publicInput ω)
      (feed d plan a ω x a.val.length) =
    payload d.address d.limits plan a.val z.1 z.2 (d.publicInput ω)
      (feed d plan a ω x a.val.length) := by
  obtain ⟨_,left⟩ := full_components env ex routes hw adv done
  obtain ⟨_,right⟩ := full_run env hw adv done
  unfold payloadWith payload
  rw [left,right]
  dsimp only
  cases (setup d.address (d.publicInput ω).cfg).run.run
    (Authority.Stream.host d.limits (d.publicInput ω).epoch z.2 0) <;> rfl

@[expose] public def resultWith (addr : Vector UInt8 4) (l : Limits)
    (codes : Components) (slots : Nat) (program : Program) (tape : Bytes) (grid : Grid l)
    (bits : Bits) : Oracle.Move :=
  match ServiceRun.readPublic bits with
  | none => idle
  | some p => select p (payloadWith addr l codes slots program tape grid p bits)

public theorem resultWith_eq (env : Conditional.Environment d plan en q)
    (ex : Responds codes.exchange) (routes : RoutesAtVisits d plan codes)
    (u : Supported d plan q a z) :
    resultWith d.address d.limits codes plan.slots a.val z.1 z.2 (live a.val.length u) =
      result d.address d.limits plan a.val z.1 z.2 (live a.val.length u) := by
  have read := ServiceRun.read_live env a.val.length u
  obtain ⟨ω,hw,hit⟩ := u
  have cell := hit
  obtain ⟨adv,_,x,run,_,_,last,t,b,w,cap,_⟩ := hit
  rw [resultWith,result,read]
  dsimp only
  rw [live,Synthesis.tape_eq _ cell run,payloadWith_eq env ex routes hw adv
    (reference env hw adv run cap).1]

end TlsAuthentication.Foundations.Signatures.Order.Observed
