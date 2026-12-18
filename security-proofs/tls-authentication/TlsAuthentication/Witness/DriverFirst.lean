module

public import TlsAuthentication.Witness.DriverLoop
import all TlsAuthentication.Witness.DriverActions
import all TlsAuthentication.Foundations.Framing
import all tls.Connection
import all tls.Connection.Driver
import all tls.Connection.State
import all tls.Records.Input
import all tls.Records.Output
import all tls.ClientComp
import all tls.Client
import all tls.Wire
import all tls.Wire.Presentation
import all tls.Random
import all HostComp
import all Partial

/-!
# The first connect writes its offer and waits for ServerHello

Run exactly three pure generator actions, send the serialized ClientHello
and ask the original record reader for the next server record. The empty
input leaves WANT_READ and inputExhausted set on the suspended connection.
-/

namespace TlsAuthentication.Witness.Site.Driver
open Spec.TlsConn Spec.TlsClient Spec.Tlsext Targets Foundations
open Spec (PartialComp HostComp)
open Handshake (Client address)

/-- State after the first call. The output still needs to be drained. -/
@[expose] public def mid (cfg : Config) (g : Rng) (r : Receiver) (bs : Bytes) : Client :=
  { cfg, rng := g, stage := .handshake r,
    transport := {output := Framing.handshakeRecord 0x0301 bs, inputExhausted := true},
    status := {wantRead := true} }

private theorem take_draw (cfg : Config) {g g' : Rng} {src : RandomSource} {bytes : Bytes}
    (draw : (g.draw env src 32).run = .pure (some (bytes,g'))) :
    Effect (action (.draw src 32)) {cfg,rng := g} bytes {cfg,rng := g'} := by
  rw [action,runAction]
  refine Effect.bind Effect.get ?_
  refine Effect.bind (a := env) (m := {cfg,rng := g}) (by rfl) ?_
  dsimp only
  rw [draw]
  rfl

private def wrote (cfg : Config) (g : Rng) (bs : Bytes) : Client :=
  {cfg,rng := g,transport := {output := Framing.handshakeRecord 0x0301 bs}}

private theorem send_offer (cfg : Config) (g : Rng) (bs : Bytes) :
    Effect (action (.send [bs])) {cfg,rng := g} () (wrote cfg g bs) := by rfl

private theorem empty_read (cfg : Config) (g : Rng) (r : Receiver) (bs : Bytes) :
    Effect readRecord {wrote cfg g bs with stage := .handshake r} none (mid cfg g r bs) := by rfl

private theorem first_continue {s t : Client}
    (initial : s.inMessage = false) (ready : Effect receiveHandshake s () t) :
    Effect continueHandshake s () t := by
  unfold continueHandshake
  refine Effect.bind Effect.get ?_
  simp only [initial, Bool.false_eq_true, ↓reduceIte]
  exact ready

private theorem start (cfg : Config) (g g' : Rng) (r : Receiver) (bs : Bytes)
    (resumeOk : Effect (resume (handshake cfg)) {cfg,rng := g} ()
      {wrote cfg g' bs with stage := .handshake r}) :
    Effect continueHandshake {cfg,rng := g} () (mid cfg g' r bs) := by
  have blocked : Records 0 {wrote cfg g' bs with stage := .handshake r} (mid cfg g' r bs) :=
    .blocked (r := r) rfl rfl (empty_read cfg g' r bs)
  have read := blocked.run (Nat.zero_le _)
  apply first_continue rfl
  unfold receiveHandshake
  refine Effect.bind Effect.get ?_
  refine Effect.bind Effect.get ?_
  refine Effect.bind resumeOk ?_
  refine Effect.bind Effect.get ?_
  refine Effect.bind Effect.get ?_
  exact Effect.bind read (by rfl)

/-- Realize the first action segment of the verified trace and return the
actual suspended receiver along with its continuation on the same trace. -/
public theorem first_wait {cfg : Config} {g0 g1 g2 g3 : Rng}
    {rand sid priv bs : Bytes} {hello : Incoming} {rest : Trace}
    (path : Runs (handshake cfg)
      (.action (.draw .publicDrbg 32) rand :: .action (.draw .publicDrbg 32) sid ::
       .action (.draw .privateDrbg 32) priv :: .action (.send [bs]) () :: .incoming hello :: rest)
      () [])
    (drawRand : (g0.draw ⟨address,epoch⟩ .publicDrbg 32).run = .pure (some (rand,g1)))
    (drawSid : (g1.draw ⟨address,epoch⟩ .publicDrbg 32).run = .pure (some (sid,g2)))
    (drawPriv : (g2.draw ⟨address,epoch⟩ .privateDrbg 32).run = .pure (some (priv,g3))) :
    ∃ r, Expects r hello rest ∧ Effect continueHandshake {cfg,rng := g0} () (mid cfg g3 r bs) := by
  have seg : Segment
      [.action (.draw .publicDrbg 32) rand,.action (.draw .publicDrbg 32) sid,
       .action (.draw .privateDrbg 32) priv,.action (.send [bs]) ()]
      {cfg,rng := g0} (wrote cfg g3 bs) :=
    .act (take_draw cfg drawRand) (.act (take_draw cfg drawSid)
      (.act (take_draw cfg drawPriv) (.act (send_offer cfg g3 bs) .nil)))
  obtain ⟨r,ex,ok⟩ := seg.wait (x := hello) (xs := rest) path
  exact ⟨r,ex,start cfg g0 g3 r bs ok⟩

end TlsAuthentication.Witness.Site.Driver
