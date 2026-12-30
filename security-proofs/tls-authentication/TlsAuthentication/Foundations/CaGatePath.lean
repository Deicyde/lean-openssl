module

public import TlsAuthentication.Foundations.CaExecRun
public import TlsAuthentication.Foundations.SignServiceRouting
import all TlsAuthentication.Foundations.CaExecPlan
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

/-!
# Replacing the service transition on the observed path

A fixed service step receives just a slot number, its two tape blocks,
the current slot and the request. Agreement at actual visits suffices
for the client log, event trace and decoded certificate. The executable
interpreter receives no service history or projection of the reference
trace.
-/

namespace TlsAuthentication.Foundations.Authority.Machine
open Targets Composition Experiment Circuit Spec.TlsConn Signatures.Order
open Targets.Recorder (actual instrument)

public abbrev StepFn :=
  Nat → Bytes → Bytes → Service.Slot → Bytes → Service.Slot × Bytes

variable {Ω S A : Type} {d : Deployment Ω S} {plan : ServicePlan S} {en : Enrollment Ω}
  {g : Game Ω S A} {p : PublicInput} {s : S} {tape : Bytes} {width : Nat}
  {q : Resources} {ω : Ω} {a : d.Attacker} {z : Advice d} {x : Observation}
  {step : StepFn}

@[expose] public def stepPlan (step : StepFn) (cred : Key → Option Bytes)
    (tape : Bytes) (width : Nat) :
    Script → (Nat → Service.Slot) → Composition.Plan Call Result World
  | .stop, _ => .stop none
  | .corrupt key next, slots =>
    stepPlan step cred tape width (next ((cred key).getD [])) slots
  | .server id packet next, slots =>
    let block := parts tape width id
    let action := step id block.1 block.2 (slots id) packet
    stepPlan step cred tape width (next action.2) (ServiceRun.update slots id action.1)
  | .client cmd next, slots =>
    .ask cmd.call fun r =>
      if (cmd.call,r) = (Call.connect,Result.ret 1) then .stop none
      else stepPlan step cred tape width (next r) slots

public theorem step_path (honest : HonestServer g plan) (sc : Script)
    {xs : List (Call × Result)} {world : World} {pending : History} {prior : List ServerSend}
    (pub : ∀ h ∈ p.directory, ∃ der cert, p.publicCertificates[h.certificateIndex]? = some der ∧
      Spec.X509.decode der = some cert ∧
      Spec.Keys.publicKey cert.tbsCertificate.subjectPublicKeyInfo = some h.key)
    (profile : plan.profile s = p)
    (fixed : ∀ id, id < plan.slots → parts tape width id =
      (g.server.ephemeral s id,plan.signCoins s id))
    (path : Composition.Branch ((Targets.compile g.server sc s pending).plan prior) xs world)
    (agree : ∀ i slot packet,
      (i,slot,packet) ∈ ServiceRun.visits plan p (ServiceRun.advice p) (g.server.ephemeral s)
        (plan.slot s) ((ServiceRun.serviceRows g.server plan sc s xs).map Prod.fst) →
      let block := parts tape width i
      step i block.1 block.2 slot packet =
        ((ServiceRun.advance plan p (ServiceRun.indices p) i block.1 slot packet).1,
          response plan g.server.sign p (g.server.credential s) i block.1 block.2 slot packet)) :
    Composition.Branch (stepPlan step (g.server.credential s) tape width sc (plan.slot s))
      xs none := by
  induction sc generalizing s pending prior xs with
  | stop =>
    rw [Targets.compile,Schedule.plan] at path
    cases path
    exact .stop
  | corrupt key next ih =>
    rw [Targets.compile] at path
    rw [stepPlan]
    simp only [ServiceRun.serviceRows] at agree
    exact ih _ profile fixed path agree
  | server id packet next ih =>
    obtain ⟨mid,reply,entries,eq⟩ :
        ∃ mid reply entries, g.server.receive s id packet = (mid,reply,entries) := ⟨_,_,_,rfl⟩
    have transition := honest.transition _ _ _ _ _ _ eq
    obtain ⟨prof,eph,slots⟩ := ServiceRun.persistent transition
    obtain ⟨keys,coins⟩ := retained transition
    have l := fun hi => congrArg Prod.fst (fixed id hi)
    have r := fun hi => congrArg Prod.snd (fixed id hi)
    have action := (ServiceRun.checked_step transition (profile.symm ▸ pub) l).1
    have sent := response_eq (cred := g.server.credential s) transition
      (profile.symm ▸ pub) (fun _ _ => rfl) l r
    have advance := ServiceRun.step_eq transition
    rw [profile] at action sent advance
    simp only [ServiceRun.serviceRows,eq,List.map_cons,ServiceRun.visits,advance,slots] at agree
    have current := agree id (plan.slot s id) packet List.mem_cons_self
    rw [Targets.compile,eq] at path
    simp only [stepPlan,current,action,sent,slots]
    rw [← keys]
    apply ih reply (prof.trans profile) (by rw [eph,coins]; exact fixed) path
    rw [eph,keys]
    exact fun _ _ _ mem => agree _ _ _ (List.mem_cons_of_mem _ mem)
  | client cmd next ih =>
    rw [Targets.compile,Schedule.plan] at path
    cases path with
    | @ask _ cont r tail _ more =>
      rw [stepPlan]
      apply Composition.Branch.ask
      by_cases cut : (cmd.call,r) = (Call.connect,Result.ret 1)
      · dsimp only at more
        rw [ite_eq_left cut] at more
        cases more
        rw [ite_eq_left cut]
        exact .stop
      rw [ite_eq_right cut]
      dsimp only at more
      rw [ite_eq_right cut] at more
      simp only [ServiceRun.serviceRows,ne_eq,not_true_eq_false,false_or,ite_eq_right cut] at agree
      exact ih r profile fixed more agree

/-- The reference service is used only in this proof predicate.
Invalid indices and already consumed slots are included. -/
@[expose] public def AgreesAtVisits (d : Deployment Ω S) (plan : ServicePlan S)
    (en : Enrollment Ω) (a : d.Attacker) (u : Ω) (v : Observation) (step : StepFn) : Prop :=
  ∀ id slot packet, (id,slot,packet) ∈ ServiceRun.actualVisits d plan a u v →
    let p := d.publicInput u
    let block := parts (serviceTape d plan u) en.signWidth id
    step id block.1 block.2 slot packet =
      ((ServiceRun.advance plan p (ServiceRun.indices p) id block.1 slot packet).1,
        response plan d.server.sign p (d.server.credential (d.initial u))
          id block.1 block.2 slot packet)

@[expose] public def runWith (addr : Vector UInt8 4) (l : Limits) (step : StepFn)
    (program : Program) (width : Nat) (tape : Bytes) (grid : Observed.Grid l)
    (p : PublicInput) (cred : Key → Option Bytes) :=
  let sc := Circuit.run p program (initialBits p)
  let prog := stepPlan step cred tape width sc (fun _ => {})
  execute (spec addr) ⟨p.cfg,Stream.host l p.epoch grid,prog⟩

public theorem run_with (env : Conditional.Environment d plan en q)
    {last : Spec.TlsConn.State} {t : Trace} {b : Wire} {w : Flight}
    (hw : d.law.support ω) (adv : advice d plan ω = z)
    (done : execute (spec d.address) (d.game.sample a ω).input = .done x)
    (cap : Captured (instrument actual) d.address (d.game.sample a ω) x last t b w)
    (agree : AgreesAtVisits d plan en a ω x step) :
    runWith d.address d.limits step a.val en.signWidth z.1 z.2
      (d.publicInput ω) (d.server.credential (d.initial ω)) =
      .done ⟨x.log,none,x.events⟩ := by
  subst z
  have ref := (Observed.reference env hw rfl done cap).1
  obtain ⟨path,run⟩ := execute_iff.mp ref
  obtain ⟨profile,slots⟩ := env.server.initial ω hw
  have replay := step_path (step := step) env.server (d.game.script a ω) (env.registry.handles ω hw).1
    profile (fun _ hi => parts_eq env.coins hw hi) (pending := []) (prior := []) path (by
      rw [funext slots]
      exact agree)
  rw [funext slots] at replay
  apply execute_iff.mpr
  refine ⟨replay,?_⟩
  obtain ⟨st,final,init,plays,events⟩ := run_iff.mp run
  exact run_iff.mpr ⟨st,final,init,plays,events⟩

@[expose] public def certificateWith (addr : Vector UInt8 4) (l : Limits)
    (step : PublicInput → (Key → Option Bytes) → StepFn)
    (program : Program) (width : Nat) (tape : Bytes) (grid : Observed.Grid l)
    (input : Bits) : Option Bytes :=
  match readInput input with
  | none => none
  | some (p,cred) =>
    let host := Stream.host l p.epoch grid
    finish addr host p.cfg ((setup addr p.cfg).run.run (host 0))
      (runWith addr l (step p cred) program width tape grid p cred)

public theorem certificate_with (env : Conditional.Environment d plan en q)
    {step : PublicInput → (Key → Option Bytes) → StepFn}
    {last : Spec.TlsConn.State} {t : Trace} {b : Wire} {w : Flight}
    (hw : d.law.support ω) (adv : advice d plan ω = z)
    (done : execute (spec d.address) (d.game.sample a ω).input = .done x)
    (yes : (Call.connect,Result.ret 1) ∈ x.log)
    (cap : Captured (instrument actual) d.address (d.game.sample a ω) x last t b w)
    (agree : AgreesAtVisits d plan en a ω x
      (step (d.publicInput ω) (d.server.credential (d.initial ω)))) :
    certificateWith d.address d.limits step a.val en.signWidth z.1 z.2
      (authorityInput d.game en.book ω) = some w.certificate.body.items := by
  obtain ⟨sent,world⟩ := (acceptance_iff (p := (d.game.sample a ω).schedule) (past := [])
    (execute_iff.mp done).1).mpr yes
  have bio := (Recorder.actual_recording d env.clock env.framing).records a ω x sent last t b w
    hw done world cap
  obtain ⟨st,init,logged⟩ := Observed.canonical_logged env hw rfl done cap
  subst z
  rw [certificateWith,read_input_exact env hw]
  dsimp only
  have run := run_with env hw rfl done cap agree
  change (setup d.address (d.publicInput ω).cfg).run.run
    (Stream.host d.limits (d.publicInput ω).epoch (advice d plan ω).2 0) = .done st at init
  rw [init,run,finish,client_certificate_no_history _ _ _ _ x]
  exact client_certificate cap bio logged (env.framing ω hw)

end TlsAuthentication.Foundations.Authority.Machine
