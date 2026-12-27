module

public import TlsAuthentication.Witness.UniformCapacityHello
import all TlsAuthentication.Witness.UniformCapacityHello
import all TlsAuthentication.Witness.UniformCapacityProgram
import all TlsAuthentication.Witness.DriverActions
import all tls.Messages.ClientHello
import all tls.Messages.KeyExchange
import all tls.Messages.Session
import all tls.Messages.Authentication
import all tls.Messages.HelloChecks
import all tls.Wire.Presentation
import all TlsAuthentication.Witness.UniformCapacityBound
import all TlsAuthentication.Witness.UniformCapacityRoom
import all tls.Connection
import all tls.Connection.State
import all tls.Connection.Driver
import all tls.Client
import all tls.ClientComp
import all tls.Records.Keys
import all tls.Records.Output
import all tls.Records.Input
import all tls.Alerts
import all tls.Wire
import all tls.Random
import all Spec
import all HostComp
import all Partial
import all Init.Data.Range.Basic
import Init.Data.Range.Lemmas

/-! # Reducing host capacity to a draw budget on the two certificate routines -/
namespace TlsAuthentication.Witness.Site.Capacity
open Spec.TlsConn Spec.Tlsext Targets Foundations
open Spec (HostComp PartialComp)
open Driver (env)
open Handshake (Client)

open Spec.TlsClient Spec.Tlsext.Presentation
open ClientComp (perform receive)
variable {α β : Type} {g : Rng} {Q : β → Rng → Prop}

private theorem receive_next {types : List HandshakeType} {f : Incoming → ClientComp β}
    (rest : ∀ m, Program Q (f m) g) : Program Q (ClientComp.receive types >>= f) g := rest

private theorem send_next {messages : List Bytes} {f : Unit → ClientComp β}
    (rest : Program Q (f ()) g) : Program Q (perform (.send messages) >>= f) g := rest

private theorem ccs_next {f : Unit → ClientComp β}
    (rest : Program Q (f ()) g) : Program Q (perform .sendChangeCipherSpec >>= f) g := rest

private theorem read_next {secret : Secret} {f : Unit → ClientComp β}
    (rest : Program Q (f ()) g) : Program Q (perform (.setReadKeys secret) >>= f) g := rest

private theorem now_next {f : Nat → ClientComp β}
    (rest : Program Q (f epoch) g) : Program Q (perform .now >>= f) g := rest

private theorem end_next {m : Incoming} {f : Unit → ClientComp β}
    (rest : Program Q (f ()) g) : Program Q (m.requireEndOfRecord >>= f) g := by
  unfold Incoming.requireEndOfRecord
  split
  · exact rest
  · trivial

/-- Bound only the two certificate routines, charging the remaining
requests of the first to the second. The session is arbitrary. -/
@[expose] public def CertificateBudget (cfg : Config) : Prop :=
  ∀ (s : Session) (cert : Handshake) (g : Rng), Room 65527 g →
    Within (fun result t left => ∀ cv : Handshake, Within (fun _ _ _ => True)
      (verifyServerSignature result.1 result.2 cv) t left)
      (verifyServerCertificate cfg epoch s cert) g 65527

private theorem certificate {cfg : Config} (h : CertificateBudget cfg) (s : Session)
    (cert : Handshake) (room : Room 65527 g) :
    Program (fun result t => ∀ cv : Handshake, Program (fun _ _ => True)
      (verifyServerSignature result.1 result.2 cv) t)
      (verifyServerCertificate cfg epoch s cert) g := by
  apply Within.program (h s cert g room) room
  intro result t left valid remain cv
  exact (valid cv).program remain (fun _ _ _ _ _ => trivial)

set_option maxHeartbeats 1200000 in
private theorem handshake_safe (root : Bytes) (h : CertificateBudget (config root))
    (ready : Room 65532 g) : Safe (handshake (config root)) g := by
  unfold Safe handshake
  apply Program.bind (first_hello (n := 65529) root ready)
  rintro ⟨hello,encoded⟩ g₁ first
  apply send_next
  apply receive_next
  intro reply
  apply checked
  intro retry
  cases retry <;> dsimp only
  case' none =>
    have room := first.shrink (by decide : 65527 ≤ 65529)
    apply returned
  case' some retry =>
    apply ccs_next
    apply Program.bind (retry_hello _ _ retry (n := 65527) first)
    rintro ⟨_,_⟩ _ room
    apply send_next
    apply receive_next
    intro _
    apply returned
  all_goals
    apply Program.bind (server_hello _ _)
    rintro s _ rfl
    apply read_next
    apply receive_next
    intro _
    apply checked
    intro s'
    apply receive_next
    intro m
    apply choice
  all_goals
    first
    | apply checked
      intro _
      apply receive_next
      intro _
      apply returned
    | apply returned
    apply now_next
    apply Program.bind (certificate h _ _ (by assumption))
    rintro ⟨_,_⟩ _ sig
    apply receive_next
    intro verify
    apply Program.bind (sig verify.toHandshake)
    intro _ _ _
    apply receive_next
    intro _
    apply end_next
    apply checked
    intro s''
    split
  all_goals
    apply internal
    intro _
    first
    | exact trivial
    | apply internal; intro _; exact trivial

/-- The verifier budget alone gives the protocol condition. The first
ClientHello uses three requests, and retry is charged at most two. -/
public theorem checked_of_certificate {issue : Issuer} (plain : Plain issue)
    (budget : ∀ ω : Tape, law.support ω → CertificateBudget (profile issue ω.1.1).cfg) :
    Checked issue := by
  intro ω hw g init
  exact handshake_safe (chain issue ω.1.1).root (budget ω hw) (initial_room plain ω init)

attribute [local irreducible] Game.HostUse HostUse.connectCalls Checked law profile credential key secret

/-- A bound on two local certificate routines suffices for the full
adaptive, per-call capacity requirement of the fixed deployment. -/
public theorem host_use {issue : Issuer} (plain : Plain issue) (r : Responder)
    (budget : ∀ ω : Tape, law.support ω → CertificateBudget (profile issue ω.1.1).cfg) :
    (deployment issue r).game.HostUse := by
  exact (HostUse.connect_iff (deployment issue r) (by exact (by decide : 192 ≤ 256))
    (fun ω _ => plain ω.1.1)).mpr (connect_calls plain (checked_of_certificate plain budget) r)

end TlsAuthentication.Witness.Site.Capacity
