module

public import TlsAuthentication.Targets.Records
public import tls.Messages.Validation

/-! # Origin of the peer history and agreement with one server session -/

namespace TlsAuthentication.Targets
open Spec.TlsConn Spec.Tlsext Spec.TlsClient Experiment Composition

/-- Only the challenger records transport I/O and compromise. A service transition
may sign and finish only under the session identifier it was asked to process. -/
@[expose] public def Server.Local {S : Type} (srv : Server S) : Prop :=
  (∀ s k sk, srv.credential s k = some sk → srv.publicKey sk = some k) ∧
  ∀ s sid packet s' reply entries, srv.receive s sid packet = (s', reply, entries) →
    srv.credential s' = srv.credential s ∧ srv.ephemeral s' = srv.ephemeral s ∧
    ∀ e ∈ entries, match e with
      | .sign op => op.sid = sid ∧ verifySignature op.key op.algorithm op.input op.output = true ∧
          ∃ sk, srv.credential s op.key = some sk ∧
            srv.sign sk op.algorithm op.input op.coins = some op.output
      | .finish id peer => id = sid ∧ ValidFinished peer
      | .corrupt _ | .client .. | .input .. | .output .. => False

/-- A session identifier cannot be reused for a second completed server handshake. -/
@[expose] public def SingleUse (h : History) : Prop :=
  (h.filterMap fun e => match e with
    | .finish id _ => some id
    | _ => none).Nodup

@[expose] public def outputFor (sid : Nat) (h : History) : Bytes :=
  h.flatMap fun e => match e with
    | .output id bs => if id = sid then bs else []
    | _ => []

@[expose] public def inputFor (sid : Nat) (h : History) : Bytes :=
  h.flatMap fun e => match e with
    | .input id bs => if id = sid then bs else []
    | _ => []

/-- Require the service to have received this offer before signing. On retry it
must have returned HRR before receiving the second ClientHello. A network packet
may contain further bytes that the service has not consumed yet. -/
@[expose] public def ReceivedOffer (id : Nat) (pre : History) (b : Wire) : Prop :=
  match b.retry with
  | none => ∃ raw rest, inputFor id pre = raw ++ rest ∧ ClearRecords raw b.outboundClear
  | some (hrr, second) =>
    ∃ first later raw rest, pre = first ++ later ∧
      ClearRecords (inputFor id first) (Wire.bytes b.clientHello) ∧
      ClearRecords (outputFor id first) (Wire.bytes hrr.toHandshake) ∧
      inputFor id later = raw ++ rest ∧ ClearRecords raw (Wire.bytes second)

/-- The service may send clear hellos earlier. Its final transition releases
the protected handshake records together, immediately after logging Finished.
The network can drop, split or combine the returned bytes without restriction. -/
@[expose] public def Issued (h : History) (id : Nat) (peer : ServerSend) (b : Wire) : Prop :=
  let s := peer.beforeFinished
  b.Valid ∧ ValidFinished peer ∧ peer.finished = b.finished.toHandshake ∧
  s.helloTranscript = b.helloBytes s.suite ∧ s.transcript = b.throughSignature s.suite ∧
  ∃ pre between after op cv reply,
    h = pre ++ [.sign op] ++ between ++ [.finish id peer, .output id reply] ++ after ∧
    ReceivedOffer id pre b ∧
    op.sid = id ∧ op.key = peer.signingKey ∧ ParsedSignature b.signature.toHandshake cv ∧
    op.algorithm = cv.algorithm ∧ op.input = b.signedBytes s.suite ∧
    op.output = cv.signature.items ∧ verifySignature op.key op.algorithm op.input op.output = true ∧
    ∃ clear encrypted rest,
      reply = clear ++ encrypted ++ rest ∧
      ClearRecords (outputFor id (pre ++ between) ++ clear) b.inboundClear ∧
      ProtectedRecords s.serverHandshakeSecret 0 encrypted b.encryptedFlight

/-- Agreement on this particular service, signing key, negotiated offer, suite,
handshake secret inputs, transcript, Finished and both application traffic secrets.
The offer is the one in effect after an optional retry. -/
@[expose] public def Matches (p : PublicInput) (h : History) (last : State)
    (w : Flight) (b : Wire) (id : Nat) : Prop :=
  ∃ peer, Issued h id peer b ∧ peer.name = p.cfg.host ∧ peer.signingKey = w.key ∧
    p.Allows p.cfg.host w.key ∧ peer.beforeFinished.offer = w.signedSession.offer ∧
    Aligned w peer ∧ peer.finished = w.finished.toHandshake ∧
    (last.records.readKeys.map TrafficKeys.secret) =
      some (peer.beforeFinished.record peer.finished).serverApplicationSecret ∧
    (last.records.writeKeys.map TrafficKeys.secret) =
      some (peer.beforeFinished.record peer.finished).clientApplicationSecret

/-- Uniqueness is within this single target client's experiment. Comparing two
different accepting clients would need an additional, multi-client experiment. -/
@[expose] public def UniquePeer (p : PublicInput) (h : History) (last : State)
    (w : Flight) (b : Wire) : Prop :=
  ∃ id, Matches p h last w b id ∧ ∀ j, Matches p h last w b j → j = id

namespace Game
variable {Ω S A : Type} (g : Game Ω S A)

/-- A property of the server's own history, even when no client accepts. The server
must have a coherent local transcript for each of its claimed completions. This does
not assert any match to the client. -/
@[expose] public def ServerOrigins : Prop :=
  ∀ a ω v, g.law.support ω →
    Composition.execute (spec g.address) (g.sample a ω).input = .done v →
    let h := g.log a ω v
    SingleUse h ∧
    (∀ id peer, Entry.finish id peer ∈ h → ∃ b, Issued h id peer b) ∧
    ∀ id peer b, Issued h id peer b →
      let s := peer.beforeFinished
      g.server.keyExchange (g.server.ephemeral (g.initial ω) id) b.outboundClear b.inboundClear =
        some (s.offer, s.suite, s.sharedSecret)

/-- Same history contract, separating local steps from global provenance. -/
@[expose] public def ServerHistory : Prop := g.server.Local ∧ g.ServerOrigins

/-- A stronger success condition than the legacy Partner predicate. In particular
all witnesses refer to one recorded execution and the same server identifier. -/
@[expose] public def Agreement (r : Recorder) (a : A) (ω : Ω) (v : Observation) : Prop :=
  let p := g.publicInput ω
  let h := g.log a ω v
  v.world = some (sends h) ∧
  ∃ last t b w, Captured r g.address (g.sample a ω) v last t b w ∧
    w.now = p.epoch ∧ b.FromBIO v last w ∧ b.Binds w ∧ UniquePeer p h last w b

/-- Failure is scored on the joint law, never conditioned on acceptance. The accepting
client may be the implementation. All private client fields are reference witnesses. -/
@[expose] public def Bad (r : Recorder) (a : A) (ω : Ω) (v : Observation) : Prop :=
  (Call.connect, Result.ret 1) ∈ v.log ∧ Fresh (g.publicInput ω) (g.log a ω v) ∧
    ¬ g.Agreement r a ω v

end Game
end TlsAuthentication.Targets
