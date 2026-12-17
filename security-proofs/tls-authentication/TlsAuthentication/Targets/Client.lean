module

public import TlsAuthentication.Targets.Game
public import tls.Messages.ClientHello
public import tls.Messages.KeyExchange
public import tls.Random
import all tls.Connection.State
import all tls.Messages.Session

/-!
# Obligations for the client-side recorder

An instrumented step is a separate, deterministic function of the original step inputs.
The certificate proof may never select an alternative execution after looking at the
server history. The implementation has no obligation to reveal these private fields.
-/

namespace TlsAuthentication.Targets
open Spec.TlsConn Experiment Composition

/-- Replay the actual hello builders, including their draws, against the same prefix
as the server authentication checks. The normal and retry cases have different actions. -/
@[expose] public def Wire.Hellos (b : Wire) (cfg : Config) (t : Trace)
    (effective : Hello) (after : Trace) : Prop :=
  ∃ first tail, Runs (buildClientHello cfg) t (first, Wire.bytes b.clientHello)
    (.action (.send [Wire.bytes b.clientHello]) () :: tail) ∧
    match b.retry with
    | none => tail = .incoming b.serverHello :: after ∧
        readHelloRetryRequest first b.serverHello = .ok none ∧ effective = first
    | some (hrr, second) =>
      ∃ retry rest, tail = .incoming hrr :: .action .sendChangeCipherSpec () :: rest ∧
        readHelloRetryRequest first hrr = .ok (some retry) ∧
        Runs (buildClientHello2 cfg first retry) rest (effective, Wire.bytes second)
          (.action (.send [Wire.bytes second]) () :: .incoming b.serverHello :: after)

/-- Pin the session at Certificate to the key exchange run with the actual offer.
A separate existential over possibly different Hello states would be insufficient. -/
@[expose] public def Wire.Negotiated (b : Wire) (cfg : Config) (t : Trace)
    (before : Session) (xs : Trace) : Prop :=
  ∃ (hello : Hello) (initial : Session),
    let after := [.action (.setReadKeys initial.serverHandshakeSecret) (),
      .incoming b.extensions] ++ b.request.toList.map Step.incoming ++ xs
    b.Hellos cfg t hello after ∧ Runs (readServerHello hello b.serverHello) after initial after ∧
    readEncryptedExtensions initial b.extensions = .ok (initial.record b.extensions) ∧
    match b.request with
    | none => before = initial.record b.extensions
    | some req => readCertificateRequest (initial.record b.extensions) req = .ok before

/-- A proposed recorder and extractor. Both must be implemented and inspected. An
erasable step alone would still allow fabricated annotations. -/
public structure Recorder where
  step : Vector UInt8 4 → State → Call → Spec.Answers → Spec.Partial ((State × Result) × Trace)
  extract : Trace → Option (Wire × Flight)

namespace Recorder
variable (r : Recorder)

/-- This includes divergent and failed calls and uses the same original state type. -/
@[expose] public def Erases : Prop :=
  ∀ addr st cmd ans,
    (match r.step addr st cmd ans with
     | .loops => Spec.Partial.loops
     | .done (result, _) => .done result) =
    (Spec.TlsConn.step addr st cmd).run.run ans

@[expose] public def incomingEvents (t : Trace) : List Event :=
  t.filterMap fun
    | .incoming m => some (.serverMessage (parseServerMessage m.toHandshake))
    | .action .. => none

/-- Recheck every draw against the real generator, in order, within one host part.
The host computation is run once per call so byte indices advance across draws. -/
@[expose] public def replayDraws (env : Env) (rng : Rng) : Trace → Spec.HostComp (Option Rng)
  | [] => pure (some rng)
  | .action (.draw source count) answer :: rest => do
    let some (bytes, next) ← (rng.draw env source count).run | return none
    if bytes = answer then replayDraws env next rest else return none
  | _ :: rest => replayDraws env rng rest

/-- Per-call audit of one observed execution. Require both the original step and
the recorded one on the same input. Check the order of events, the actual call's
clock, and the absence of handshake activity in memory BIO and error inspection calls. -/
public inductive Logged (r : Recorder) (addr : Vector UInt8 4) (host : Spec.Host) :
    Nat → State → List (Call × Result) → State → Trace → Prop where
  | nil {i s} : Logged r addr host i s [] s []
  | cons {i s q ans mid chunk tail last rest}
      (original : (Spec.TlsConn.step addr s q).run.run (host (i + 1)) = .done (mid, ans))
      (traced : r.step addr s q (host (i + 1)) = .done ((mid, ans), chunk))
      (events : mid.events = s.events ++ incomingEvents chunk)
      (clock : ∀ n, Step.action .now n ∈ chunk → n = host (i + 1) .clock 0 / 10^9)
      (random : (replayDraws ⟨addr, host (i + 1) .clock 0 / 10^9⟩ s.rng chunk).run
        (host (i + 1)) = some mid.rng)
      (active : q ≠ .connect → chunk = [])
      (more : Logged r addr host (i + 1) mid tail last rest) :
      Logged r addr host i s ((q,ans) :: tail) last (chunk ++ rest)

end Recorder

/-- The target client execution must simultaneously replay the original API, expose
the same checked flight on this trace, and have the recorded application's two keys. -/
@[expose] public def Captured (r : Recorder) (addr : Vector UInt8 4) (x : Sample)
    (v : Observation) (last : State) (t : Trace) (b : Wire) (w : Flight) : Prop :=
  ReferenceEnd addr x v last ∧ last.stage = .connected ∧
  (∃ start, (setup addr x.config).run.run (x.host 0) = .done start ∧
    r.Logged addr x.host 0 start v.log last t) ∧
  r.extract t = some (b, w) ∧ b.Records t ∧
  Runs (handshake x.config) t () [] ∧
  w.CheckedAt x.config (fun xs => PostHello w.before t xs ∧ b.Negotiated x.config t w.before xs) ∧
  Evidence x.config last w

namespace Game
variable {Ω S A : Type} (g : Game Ω S A)

/-- Every observed success, even one on a compromised service, must have a deterministic
explanation. No freshness, signature or PKI hypothesis can discard a success here. -/
@[expose] public def CaptureAll (r : Recorder) : Prop :=
  ∀ a ω v sent, g.law.support ω →
    Composition.execute (spec g.address) (g.sample a ω).input = .done v →
    v.world = some sent →
    ∃ last t b w, Captured r g.address (g.sample a ω) v last t b w

/-- The observation must not allow cherry-picking a different wire exchange or key. -/
@[expose] public def UniqueCapture (r : Recorder) : Prop :=
  ∀ a ω v last t b w last' t' b' w', g.law.support ω →
    Captured r g.address (g.sample a ω) v last t b w →
    Captured r g.address (g.sample a ω) v last' t' b' w' →
    last = last' ∧ t = t' ∧ b = b' ∧ w = w'

/-- Concrete offline consistency of the recorded certificate validation time. -/
@[expose] public def ValidationTime (r : Recorder) : Prop :=
  ∀ a ω v last t b w, g.law.support ω →
    Captured r g.address (g.sample a ω) v last t b w →
    w.now = (g.publicInput ω).epoch

/-- Match the *original* existential Unauthorized event, over all its possible
witnesses. Proving a property of one selected witness is insufficient for this goal. -/
@[expose] public def UnauthorizedZero : Prop :=
  ∀ a, g.law.probability
    (AtAccept g.address (g.sample a) (g.policy a) (Unauthorized (g.policy a))) = 0

/-- A separate local PKI target. The path is checked by the original validator.
The approved service key must arise from the independently fixed directory.
Use only in an explicitly justified, closed trust profile. -/
@[expose] public def ClosedTrust : Prop :=
  ∀ ω, g.law.support ω → ∀ session msg key xs ys,
    let p := g.publicInput ω
    CertificateAccepted p.cfg p.epoch session msg key xs ys →
    p.Allows p.cfg.host key

/-- For legacy witnesses the reported key is the stable link. This target is stronger
than a property of the clock or signature in a single, chosen trace. -/
@[expose] public def ReportedKeyUnique : Prop :=
  ∀ a ω v sent k k', g.law.support ω →
    Composition.execute (spec g.address) (g.sample a ω).input = .done v →
    v.world = some sent → ReportedKey v.events k → ReportedKey v.events k' → k = k'

end Game
end TlsAuthentication.Targets
