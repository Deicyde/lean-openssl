module

public import TlsAuthentication.Foundations.SessionSourcePlayer
import all TlsAuthentication.Foundations.SessionSourceInput
import all TlsAuthentication.Foundations.SessionSourceIssued
import all TlsAuthentication.Foundations.Service
import all TlsAuthentication.Foundations.CaptureRun
import all TlsAuthentication.Targets.Game
import all TlsAuthentication.Experiment
import all TlsAuthentication.Composition
import all TlsAuthentication.Replay
import all tls.Connection
import all tls.Connection.State
import all tls.Messages.Session
import all Partial
import all HostComp
import all Spec

/-!
# Stopping the reference experiment before the chosen reply

Run setup and client calls using their exact host indices. Execute the
same script, including corruptions, arbitrary other slots and retries.
At the first issuing request in the chosen slot stop without calling
the server receive function. No response for this issue, future client
result or private history is an input to the computation.
-/

namespace TlsAuthentication.Foundations.Origins.SessionCut.Batch
open Targets Composition Experiment Spec.TlsConn Spec.Tls13 Service Channel Oracle

variable {Ω S A : Type} {g : Game Ω S A} {plan : ServicePlan S} {srv : Server S}
  {st next : S} {h : History} {id i : Nat} {peer : ServerSend} {b : Wire}
  {packet reply : Bytes} {host : Spec.Host} {addr : Vector UInt8 4}
  {a : A} {ω : Ω} {v : Observation}

@[expose] public def issuing (plan : ServicePlan S) (st : S) (id : Nat) (packet : Bytes) : Bool :=
  let now := {plan.slot st id with pending := (plan.slot st id).pending ++ packet}
  match plan.choose (plan.profile st) id now with
  | .issue _ => true
  | .buffer => false
  | .reject => false
  | .retry _ _ => false

@[expose] public def previewLoop (srv : Server S) (plan : ServicePlan S)
    (id : Nat) (addr : Vector UInt8 4) (host : Spec.Host) :
    Script → S → Nat → State → Option (List Bytes)
  | .stop,_,_,_ => none
  | .client cmd next,st,k,c =>
    match stepAt (spec addr) host k c cmd.call with
    | .loops => none
    | .done (c',r) =>
      if (cmd.call,r) = (Call.connect, Result.ret 1) then none
      else previewLoop srv plan id addr host (next r) st (k+1) c'
  | .corrupt key next,st,k,c =>
    previewLoop srv plan id addr host (next ((srv.credential st key).getD [])) st k c
  | .server i packet next,st,k,c =>
    if i = id ∧ issuing plan st i packet = true then some [packet]
    else
      let (mid,reply,_) := srv.receive st i packet
      let more := previewLoop srv plan id addr host (next reply) mid k c
      if i = id then more.map (packet :: ·) else more

@[expose] public def preview (g : Game Ω S A) (plan : ServicePlan S) (id : Nat)
    (a : A) (ω : Ω) : Option (List Bytes) :=
  match ((spec g.address).setup (g.publicInput ω).cfg).run.run (g.host ω 0) with
  | .loops => none
  | .done c =>
    previewLoop g.server plan id g.address (g.host ω) (g.script a ω) (g.initial ω) 0 c

private theorem issue_of_build {pair : Suite × Source}
    (yes : fromStep srv plan st id packet = some pair) :
    issuing plan st id packet = true := by
  unfold fromStep build at yes
  unfold issuing
  dsimp only at yes ⊢
  split <;> rename_i chosen <;> rw [chosen] at yes <;> first | contradiction | rfl

private theorem no_prior_issue (step : plan.Step srv st i packet next reply h)
    (allowed : i < plan.slots) (active : (plan.slot st i).consumed = false)
    (future : (plan.slot next i).consumed = false) : issuing plan st i packet ≠ true := by
  unfold ServicePlan.Step at step
  rw [ite_eq_left ⟨allowed,active⟩] at step
  have chosen := step.2.2.2.2.2
  unfold issuing
  dsimp only
  split at chosen
  · rename_i eq; rw [eq]; simp
  · rename_i eq; rw [eq]; simp
  · rename_i first hrr eq; rw [eq]; simp
  · rw [chosen.1] at future
    contradiction

private theorem inspect_next (step : plan.Step srv st i packet next reply h)
    (allowed : id < plan.slots) (future : (plan.slot next id).consumed = false)
    (later : List Bytes) :
    inspect srv plan st id (if i = id then packet :: later else later) =
      inspect srv plan next id later := by
  let events := later.map (Targets.Entry.input id)
  have exactInputs : inputs id events = later := by
    induction later with
    | nil => rfl
    | cons x xs ih =>
      change inputs id (.input id x :: _) = _
      change inputs id (xs.map (Targets.Entry.input id)) = xs at ih
      simp [inputs] at ih ⊢
      exact ih
  have eq := (inspect_later step allowed future events).2
  rw [inputs_append,inputs_append,inputs_append,no_step_input id step,exactInputs,
    show inputs id [.output i reply] = [] by rfl,List.append_nil,List.append_nil] at eq
  split
  · rename_i same
    rw [show inputs id [.input i packet] = [packet] by simp [inputs,same]] at eq
    exact eq
  · rename_i diff
    rw [show inputs id [.input i packet] = [] by simp [inputs,diff]] at eq
    exact eq

private theorem preview_steps (honest : HonestServer g plan) (program : Script)
    (st : S) (log : List (Call × Result)) {k : Nat} {c last : State}
    (steps : Plays (spec addr) host k c (log.map Prod.fst) (log.map Prod.snd) last)
    (member : Targets.Entry.finish id peer ∈ history g.server program st log) :
    ∃ packets, previewLoop g.server plan id addr host program st k c = some packets ∧
      packets <+: inputs id (history g.server program st log) ∧
      ∀ later, inspect g.server plan st id (packets ++ later) =
        inspect g.server plan st id (inputs id (history g.server program st log)) := by
  induction program generalizing st log k c with
  | stop => rw [history] at member; contradiction
  | client cmd next ih =>
    cases log with
    | nil => rw [history] at member; contradiction
    | cons pair tail =>
      obtain ⟨call,r⟩ := pair
      rw [history] at member ⊢
      split at member
      · contradiction
      split at member
      · simp at member
      · rename_i same running
        have eq : call = cmd.call := Classical.byContradiction same
        subst call
        obtain ⟨mid,step,rest⟩ := Recorder.plays_cons steps
        rw [ite_eq_right same,ite_eq_right running,previewLoop,step]
        dsimp only
        rw [ite_eq_right running]
        exact ih r st tail rest (by simpa using member)
  | corrupt key next ih =>
    rw [history] at member
    exact ih ((g.server.credential st key).getD []) st log steps (by simpa using member)
  | server i packet next ih =>
    obtain ⟨st',reply,entries,received⟩ :
        ∃ st' reply entries, g.server.receive st i packet = (st',reply,entries) :=
      ⟨_,_,_,rfl⟩
    rw [history,received] at member ⊢
    simp only [List.mem_append,List.mem_singleton,reduceCtorEq,false_or,or_false] at member
    have step := honest.transition _ _ _ _ _ _ received
    dsimp only
    rw [previewLoop,inputs_append,inputs_append,inputs_append,no_step_input id step,
      show inputs id [.output i reply] = [] by rfl,List.append_nil,List.append_nil]
    rcases member with here | later
    · obtain ⟨rfl,_,_,_,src,raw,built,_⟩ := step_source step here
      rw [ite_eq_left ⟨rfl,issue_of_build built⟩,
        show inputs id [.input id packet] = [packet] by simp [inputs]]
      exact ⟨[packet],rfl,⟨_,rfl⟩,fun _ =>
        (inspect_first built _).trans (inspect_first built _).symm⟩
    · obtain ⟨allowed,active,_⟩ := source_history honest (next reply) st' log later
      have prev := (inspect_later step allowed active []).1
      have skip : ¬(i = id ∧ issuing plan st i packet = true) := by
        rintro ⟨rfl,ready⟩
        exact no_prior_issue step allowed prev active ready
      obtain ⟨packets,pre,⟨extra,eq⟩,stable⟩ := ih reply st' log steps later
      rw [ite_eq_right skip,received]
      dsimp only
      rw [pre]
      by_cases same : i = id
      · subst i
        rw [ite_eq_left rfl,show inputs id [.input id packet] = [packet] by simp [inputs]]
        refine ⟨packet :: packets,rfl,⟨extra,by rw [List.cons_append,eq]; rfl⟩,?_⟩
        intro suffix
        have keep := inspect_next step allowed active
        simp only [↓reduceIte] at keep
        exact (keep _).trans ((stable suffix).trans (keep _).symm)
      · rw [ite_eq_right same,show inputs id [.input i packet] = [] by simp [inputs,same]]
        refine ⟨packets,rfl,⟨extra,eq⟩,?_⟩
        intro suffix
        have keep := inspect_next step allowed active
        simp only [same,↓reduceIte] at keep
        exact (keep _).trans ((stable suffix).trans (keep _).symm)

/-- Setup, client host progression and all prior adaptive calls in the
reference experiment agree up to the issuing input. The suffix of slot
requests can be replaced by any list, including the empty list. -/
public theorem preview_issued (honest : HonestServer g plan)
    (done : Composition.execute (spec g.address) (g.sample a ω).input = .done v)
    (issued : Issued (g.log a ω v) id peer b) :
    ∃ packets, preview g plan id a ω = some packets ∧
      packets <+: inputs id (g.log a ω v) ∧
      ∀ later, inspect g.server plan (g.initial ω) id (packets ++ later) =
        inspect g.server plan (g.initial ω) id (inputs id (g.log a ω v)) := by
  obtain ⟨first,last,setup,steps,_⟩ := run_iff.mp (execute_iff.mp done).2
  change ((spec g.address).setup (g.publicInput ω).cfg).run.run (g.host ω 0) =
    .done first at setup
  unfold preview
  rw [setup]
  exact preview_steps honest (g.script a ω) (g.initial ω) v.log steps (finish_mem issued)

/-- The entire precomputation. No response or endpoint observation
is an argument. -/
@[expose] public def precompute (g : Game Ω S A) (plan : ServicePlan S) (id : Nat)
    (a : A) (ω : Ω) : Option (Suite × Source) :=
  (preview g plan id a ω).bind (inspect g.server plan (g.initial ω) id)

public theorem precompute_issued (honest : HonestServer g plan)
    (done : Composition.execute (spec g.address) (g.sample a ω).input = .done v)
    (issued : Issued (g.log a ω v) id peer b) :
    let s := peer.beforeFinished.suite
    let k := peer.beforeFinished.serverHandshakeSecret
    let tx := outgoing id (g.log a ω v)
    ∃ src, precompute g plan id a ω = some (s,src) ∧
      peer.beforeFinished.helloTranscript = src.hellos s ∧
      peer.beforeFinished.transcript = src.transcript s ∧
      Wire.bytes peer.finished = src.finished s (macKey k) ∧
      (∀ fk, src.parts s fk = src.fragments s fk) ∧
      (src.parts s (macKey k)).flatten = b.encryptedFlight ∧
      SealedPackets k 0 (src.parts s (macKey k)) tx := by
  obtain ⟨packets,run,_,agree⟩ := preview_issued honest done issued
  obtain ⟨src,built,rest⟩ := issued_source honest a ω v issued
  refine ⟨src,?_,rest⟩
  unfold precompute
  rw [run,Option.bind_some,← built,← agree [],List.append_nil]

/-- A local evaluation with an arbitrary response and continuation state at
the chosen issuing operation. No condition is placed on this replacement. -/
@[expose] public def replaceIssue (srv : Server S) (plan : ServicePlan S) (id : Nat)
    (supply : S → Bytes → S × Bytes × History) : Server S :=
  {srv with receive := fun st i packet =>
    if i = id ∧ issuing plan st i packet = true then supply st packet
    else srv.receive st i packet}

private theorem preview_replace (srv : Server S) (plan : ServicePlan S) (id : Nat)
    (supply : S → Bytes → S × Bytes × History) (program : Script) (st : S)
    (k : Nat) (c : State) :
    previewLoop (replaceIssue srv plan id supply) plan id addr host program st k c =
      previewLoop srv plan id addr host program st k c := by
  induction program generalizing st k c with
  | stop => rfl
  | client cmd next ih =>
    rw [previewLoop,previewLoop]
    split
    · rfl
    split
    · rfl
    exact ih _ _ _ _
  | corrupt key next ih =>
    rw [previewLoop,previewLoop]
    exact ih _ _ _ _
  | server i packet next ih =>
    rw [previewLoop,previewLoop]
    split
    · rfl
    rename_i skip
    have same : (replaceIssue srv plan id supply).receive st i packet =
        srv.receive st i packet := by simp only [replaceIssue,skip,↓reduceIte]
    rw [same]
    obtain ⟨mid,reply,entries,eq⟩ :
        ∃ mid reply entries, srv.receive st i packet = (mid,reply,entries) := ⟨_,_,_,rfl⟩
    rw [eq]
    dsimp only
    rw [ih]

/-- The precomputed source is unchanged even if the chosen issuance
returns arbitrary bytes, writes a different private history and changes
every subsequently visible service slot. -/
public theorem precompute_replace (g : Game Ω S A) (plan : ServicePlan S) (id : Nat)
    (a : A) (ω : Ω) (supply : S → Bytes → S × Bytes × History) :
    precompute {g with server := replaceIssue g.server plan id supply} plan id a ω =
      precompute g plan id a ω := by
  have same : preview {g with server := replaceIssue g.server plan id supply} plan id a ω =
      preview g plan id a ω := by
    unfold preview
    dsimp only [Game.script]
    split
    · rfl
    exact preview_replace _ _ _ _ _ _ _ _
  rw [precompute,precompute,same]
  rfl

end TlsAuthentication.Foundations.Origins.SessionCut.Batch
