module

public import TlsAuthentication.Targets.Transcript

/-!
# Public and private inputs of the server-authentication experiment

This module fixes the interfaces and projections used by the open goals. A concrete
distribution, server transition system and bounded adversary interpreter are parameters.
There is no certificate authority, honest server or security assumption supplied by Lean.
-/

namespace TlsAuthentication.Targets
open Spec.TlsConn Spec.Tlsext Experiment Composition

public abbrev Bytes := List UInt8
public abbrev Key := Spec.Keys.PublicKey

/-- A grant is an independent service-to-key assignment, in seconds, on [start, stop).
The name is the exact reference identifier in the deployment's chosen normalization. -/
public structure Grant where
  name : Bytes
  key : Key
  certificateIndex : Nat
  start : Nat
  stop : Nat

/-- Public initialization precedes network interaction. The trust directory is distinct
from the bytes fed to the TLS verifier. Epoch is constant in this first profile. -/
public structure PublicInput where
  cfg : Config
  epoch : Nat
  directory : List Grant
  publicCertificates : List Bytes

@[expose] public def PublicInput.Allows (p : PublicInput) (name : Bytes) (key : Key) : Prop :=
  ∃ grant ∈ p.directory, grant.name = name ∧ grant.key = key ∧
    grant.start ≤ p.epoch ∧ p.epoch < grant.stop

/-- Signing and the subsequent send are separate. Even an abandoned attempt can sign.
The signature record stores the actual message bytes and the actual output bytes. -/
public structure Signing where
  sid : Nat
  key : Key
  algorithm : SignatureScheme
  input : Bytes
  coins : Bytes
  output : Bytes

public inductive Entry where
  | sign (op : Signing)
  | finish (sid : Nat) (peer : ServerSend)
  | corrupt (key : Key)
  | client (call : Call) (reply : Result)
  | input (sid : Nat) (bytes : Bytes)
  | output (sid : Nat) (bytes : Bytes)

public abbrev History := List Entry

@[expose] public def sends (h : History) : List ServerSend :=
  h.filterMap fun e => match e with
    | .finish _ peer => some peer
    | _ => none

@[expose] public def clientLog (h : History) : List (Call × Result) :=
  h.filterMap fun e => match e with
    | .client q r => some (q, r)
    | _ => none

/-- No exposure of any active signing key for the service before the cut. The
interface offers no client secrets or ephemeral reveals. Other services may be corrupted. -/
@[expose] public def Fresh (p : PublicInput) (h : History) : Prop :=
  ∀ k, p.Allows p.cfg.host k → Entry.corrupt k ∉ h

/-- The adversary sees public replies. Only the challenger can emit private log entries. -/
public inductive Script where
  | stop
  | client (cmd : Command) (next : Result → Script)
  | server (sid : Nat) (packet : Bytes) (next : Bytes → Script)
  | corrupt (key : Key) (next : Bytes → Script)

/-- Fix the algorithms before the experiment. Signing takes the private encoding,
scheme, input and coins. The key exchange checks both clear hello streams against
the session's private tape and returns the offer, suite and shared secret.
All of these algorithms need concrete, independently reviewed instantiations. -/
public structure Server (S : Type) where
  receive : S → Nat → Bytes → S × Bytes × History
  credential : S → Key → Option Bytes
  publicKey : Bytes → Option Key
  sign : Bytes → SignatureScheme → Bytes → Bytes → Option Bytes
  ephemeral : S → Nat → Bytes
  keyExchange : Bytes → Bytes → Bytes → Option (ClientHello × Spec.Tls13.Suite × Bytes)

variable {S Ω A : Type}

/-- Compile an interaction to the existing schedule. The continuation never gets
the private server history. The schedule itself cuts off at the first successful connect. -/
@[expose] public def compile (srv : Server S) : Script → S → History → Schedule
  | .stop, _, _ => .stop
  | .client cmd next, s, pending =>
    .issue (sends pending) cmd fun r => compile srv (next r) s []
  | .server id packet next, s, pending =>
    let (s', reply, entries) := srv.receive s id packet
    compile srv (next reply) s' (pending ++ entries)
  | .corrupt key next, s, pending =>
    compile srv (next ((srv.credential s key).getD [])) s (pending ++ [.corrupt key])

/-- Reconstruct the private history from the same state machine and observed public
replies. No continuation following the accepting reply is consulted. On nonaccepting
runs, the log stops at the end of the schedule. -/
@[expose] public def history (srv : Server S) : Script → S → List (Call × Result) → History
  | .stop, _, _ => []
  | .client _ _, _, [] => []
  | .client cmd next, s, (call,r) :: tail =>
    if call ≠ cmd.call then []
    else if (call,r) = (Call.connect, Result.ret 1) then [.client call r]
    else .client call r :: history srv (next r) s tail
  | .server id packet next, s, log =>
    let (s', reply, entries) := srv.receive s id packet
    [.input id packet] ++ entries ++ [.output id reply] ++ history srv (next reply) s' log
  | .corrupt key next, s, log =>
    .corrupt key :: history srv (next ((srv.credential s key).getD [])) s log

/-- Fixed before the adversary is selected. The interpreter accounts for computation,
program size and advice. The separate depth bound is checked over every branch. -/
public structure Limits where
  work : Nat
  rounds : Nat
  bytesPerPart : Nat

@[expose] public def Within : Nat → Script → Prop
  | _, .stop => True
  | 0, _ => False
  | n + 1, .client _ next => ∀ r, Within n (next r)
  | n + 1, .server _ _ next => ∀ bs, Within n (next bs)
  | n + 1, .corrupt _ next => ∀ bs, Within n (next bs)

/-- One fixed finite experiment. A program is chosen before the joint tape is drawn.
The interpreter can inspect the public input only. Randomized attackers can be treated
as mixtures of deterministic programs when the random coins are independent. -/
public structure Game (Ω S A : Type) where
  address : Vector UInt8 4
  law : Law Ω
  publicInput : Ω → PublicInput
  host : Ω → Spec.Host
  initial : Ω → S
  server : Server S
  limits : Limits
  interpret : Nat → A → PublicInput → Script

namespace Game
variable (g : Game Ω S A)

@[expose] public def script (a : A) (ω : Ω) : Script :=
  g.interpret g.limits.work a (g.publicInput ω)

@[expose] public def sample (a : A) (ω : Ω) : Sample :=
  ⟨(g.publicInput ω).cfg, g.host ω, compile g.server (g.script a ω) (g.initial ω) []⟩

@[expose] public def log (a : A) (ω : Ω) (v : Observation) : History :=
  history g.server (g.script a ω) (g.initial ω) v.log

@[expose] public def referenceLog (a : A) (ω : Ω) : History :=
  match Composition.execute (spec g.address) (g.sample a ω).input with
  | .loops => []
  | .done v => g.log a ω v

/-- Adapter to the original bound. A diverging reference has no accepting observation.
The stronger implementation goal below evaluates freshness on its own public log. -/
@[expose] public def policy (a : A) : Policy Ω where
  fresh ω := Fresh (g.publicInput ω) (g.referenceLog a ω)
  authorized ω := (g.publicInput ω).Allows

@[expose] public def signatures (a : A) : SigningLog Ω :=
  fun ω k msg => ∃ op, Entry.sign op ∈ g.referenceLog a ω ∧ op.key = k ∧ op.input = msg

/-- Eligibility is a goal for the interpreter, never an adversary-dependent premise
that can discard attacks after seeing a result. -/
@[expose] public def Bounded : Prop :=
  ∀ a ω, g.law.support ω → Within g.limits.rounds (g.script a ω)

/-- Check every clock request against the fixed profile epoch. The host supplies
nanoseconds and the client checks whole seconds. -/
@[expose] public def Clock : Prop :=
  ∀ ω, g.law.support ω → ∀ part index,
    g.host ω part .clock index / 10^9 = (g.publicInput ω).epoch

@[expose] public def HistoryProjection : Prop :=
  ∀ a ω v, g.law.support ω →
    Composition.execute (spec g.address) (g.sample a ω).input = .done v →
    clientLog (g.log a ω v) = v.log ∧
    ∀ sent, v.world = some sent → sends (g.log a ω v) = sent

end Game
end TlsAuthentication.Targets
