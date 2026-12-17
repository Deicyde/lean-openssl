module

public import Spec
public import TlsAuthentication.Composition
public import TlsAuthentication.Finished
import all Spec
import all tls.Connection.State
import all tls.Messages.Session
import all tls.Wire

/-!
# First successful SSL_connect in an interactive environment

This is a goal for a protocol proof. The environment supplies a private history of
server sends. Composition is uniform in that environment, including ones with no
server sends at all. It does not establish that an environment is honest or secure.
-/

namespace TlsAuthentication.Experiment
open Spec.TlsConn Spec.Tlsext TlsAuthentication.Composition

/-- A proposed server-side witness at the instant of sending Finished. This proof data,
including the key schedule, is private to the game. No such state is exposed by the API. -/
public structure ServerSend where
  name : List UInt8
  signingKey : Spec.Keys.PublicKey
  beforeFinished : Session
  finished : Handshake

/-- Calls permitted during the initial connect phase. Application data and post-handshake
operations are outside this particular experiment. The general composition theorem
allows every call. -/
public inductive Command where
  | connect
  | feed (bytes : List UInt8)
  | drain (count : Nat)
  | getError (ret : Int)

@[expose] public def Command.call : Command → Call
  | .connect => .connect
  | .feed bytes => .bioWrite bytes
  | .drain n => .bioRead n
  | .getError ret => .getError ret

/-- A finite interaction after fixing a joint random tape. At a node the environment
records any server sends since the previous call, issues a command, then can branch on
the client's reply. Sends are accumulated by the game and cannot be retracted. -/
public inductive Schedule where
  | stop
  | issue (sent : List ServerSend) (cmd : Command) (next : Result → Schedule)

public abbrev World := Option (List ServerSend)
public abbrev Observation := View Call Result Event World
public abbrev Input := Trial Config Call Result World

/-- Stop immediately on the first successful connect. The continuation cannot supply
a post-hoc partner or make a later loop erase an earlier acceptance. -/
@[expose] public def Schedule.plan : Schedule → List ServerSend → Plan Call Result World
  | .stop, _ => .stop none
  | .issue sent cmd next, past =>
    .ask cmd.call fun r =>
      if (cmd.call, r) = (Call.connect, Result.ret 1) then .stop (some (past ++ sent))
      else (next r).plan (past ++ sent)

/-- Parameters and fixed random choices of a single sampled execution. -/
public structure Sample where
  config : Config
  host : Spec.Host
  schedule : Schedule

@[expose] public def Sample.input (x : Sample) : Input :=
  ⟨x.config, x.host, x.schedule.plan []⟩

/-- The only accepting branches end at their first successful connect. -/
public theorem first_success {p : Schedule} {past sent : List ServerSend}
    {log : List (Call × Result)} (b : Branch (p.plan past) log (some sent)) :
    ∃ pre, log = pre ++ [(.connect, .ret 1)] ∧ (Call.connect, Result.ret 1) ∉ pre := by
  induction p generalizing past log with
  | stop =>
    rw [Schedule.plan] at b
    cases b
  | issue prior cmd next ih =>
    rw [Schedule.plan] at b
    cases b with
    | @ask _ _ r rest _ tail =>
      dsimp only at tail
      split at tail
      · rename_i eq
        cases tail
        exact ⟨[], by rw [eq]; rfl, List.not_mem_nil⟩
      · rename_i ne
        obtain ⟨pre, rfl, absent⟩ := ih r tail
        exact ⟨(cmd.call, r) :: pre, rfl, fun h => (List.mem_cons.mp h).elim
          (fun e => ne e.symm) absent⟩

/-- A stopped, nonaccepting branch has no successful connect anywhere in its log. -/
public theorem no_success {p : Schedule} {past : List ServerSend} {log : List (Call × Result)}
    (b : Branch (p.plan past) log none) : (Call.connect, Result.ret 1) ∉ log := by
  induction p generalizing past log with
  | stop =>
    rw [Schedule.plan] at b
    cases b
    exact List.not_mem_nil
  | issue prior cmd next ih =>
    rw [Schedule.plan] at b
    cases b with
    | @ask _ _ r rest _ tail =>
      dsimp only at tail
      split at tail
      · cases tail
      · rename_i ne
        exact fun h => (List.mem_cons.mp h).elim (fun e => ne e.symm) (ih r tail)

/-- The private send log is present exactly on successful connect. -/
public theorem acceptance_iff {p : Schedule} {past : List ServerSend}
    {log : List (Call × Result)} {world : World} (b : Branch (p.plan past) log world) :
    (∃ sent, world = some sent) ↔ (Call.connect, Result.ret 1) ∈ log := by
  cases world with
  | none =>
    constructor
    · rintro ⟨_, h⟩
      cases h
    · intro h
      exact (no_success b h).elim
  | some sent =>
    obtain ⟨pre, rfl, _⟩ := first_success b
    exact ⟨fun _ => List.mem_append_right _ List.mem_cons_self, fun _ => ⟨sent, rfl⟩⟩

/-- Replay the observed I/O against the reference client. Only the reference state is
quantified here. The implementation may represent keys or even sessions differently. -/
@[expose] public def ReferenceEnd (address : Vector UInt8 4) (x : Sample)
    (v : Observation) (last : State) : Prop :=
  ∃ start, (setup address x.config).run.run (x.host 0) = .done start ∧
    Plays (spec address) x.host 0 start (v.log.map Prod.fst) (v.log.map Prod.snd) last ∧
    last.events = v.events

/-- Authorization and freshness are separate obligations of the environment.
Both are functions of the shared tape and their explicit arguments. Independence
from other quantities, if needed, must be proved for the instantiated game. -/
public structure Policy (Ω : Type) where
  fresh : Ω → Prop
  authorized : Ω → List UInt8 → Spec.Keys.PublicKey → Prop

/-- The recorded leaf key occurs in the same reference history. Event membership alone
does not prove validation, since the driver records the message before checking it. -/
@[expose] public def ReportedKey (events : List Event) (key : Spec.Keys.PublicKey) : Prop :=
  ∃ leaf others, Event.serverMessage (.certificate (leaf :: others)) ∈ events ∧
    Spec.Keys.publicKey leaf.tbsCertificate.subjectPublicKeyInfo = some key

/-- A concrete agreement target for this initial experiment. The recorded server Finished
must be correct for its own session and yield both application secrets of the reference
client. This test does not independently identify the client's entire transcript. -/
@[expose] public def Partner {Ω : Type} (policy : Policy Ω) (ω : Ω) (cfg : Config)
    (last : State) (peer : ServerSend) : Prop :=
  peer.name = cfg.host ∧ policy.authorized ω cfg.host peer.signingKey ∧
  ReportedKey last.events peer.signingKey ∧
  peer.finished.msg_type = HandshakeType.finished ∧
  peer.finished.body.items = expectedFinished peer.beforeFinished ∧
  let final := peer.beforeFinished.record peer.finished
  (last.records.readKeys.map TrafficKeys.secret) = some final.serverApplicationSecret ∧
  (last.records.writeKeys.map TrafficKeys.secret) = some final.clientApplicationSecret

/-- Fresh acceptance without a matching authorized server send in the pre-acceptance
history. Failure to reconstruct a matching reference state also counts as a failure. -/
@[expose] public def Failure {Ω : Type} (address : Vector UInt8 4) (policy : Policy Ω)
    (sample : Ω → Sample) (ω : Ω) (v : Observation) : Prop :=
  policy.fresh ω ∧ ∃ sent, v.world = some sent ∧
    ¬ ∃ last, ReferenceEnd address (sample ω) v last ∧ last.stage = .connected ∧
      ∃ peer ∈ sent, Partner policy ω (sample ω).config last peer

variable {Ω : Type} {address : Vector UInt8 4}

@[expose] public noncomputable def risk (address : Vector UInt8 4)
    (i : Implementation) (d : Law Ω) (sample : Ω → Sample) (policy : Policy Ω) : Rat :=
  d.probability (Observed i (fun ω => (sample ω).input) (Failure address policy sample))

/-- Substitution for the TLS authentication experiment. No assertion about the security
of the specification is required to prove equality. -/
public theorem risk_eq (verified : VerifiedImplementation address) (d : Law Ω)
    (sample : Ω → Sample) (policy : Policy Ω)
    (covered : ∀ ω, d.support ω → Covered verified (sample ω).input) :
    risk address verified.impl d sample policy = risk address (spec address) d sample policy :=
  probability_eq verified d _ _ covered

/-- A conditional implementation proof is usable even without total coverage. The
residual term includes any spec divergence before the experiment stops. -/
public theorem risk_le (verified : VerifiedImplementation address) (d : Law Ω)
    (sample : Ω → Sample) (policy : Policy Ω) :
    risk address verified.impl d sample policy ≤ risk address (spec address) d sample policy +
      d.probability (fun ω => ¬ Covered verified (sample ω).input) :=
  probability_le verified d _ _

/-- With no recorded sends, every fresh acceptance counts as a failure. In particular,
the definition of an accepting branch does not assume the existence of a partner. -/
public theorem empty_history {policy : Policy Ω} {sample : Ω → Sample} {ω : Ω}
    {v : Observation} (h : v.world = some []) :
    Failure address policy sample ω v ↔ policy.fresh ω := by
  refine ⟨fun hf => hf.1, fun fresh => ⟨fresh, [], h, ?_⟩⟩
  rintro ⟨_, _, _, _, mem, _⟩
  cases mem

end TlsAuthentication.Experiment
