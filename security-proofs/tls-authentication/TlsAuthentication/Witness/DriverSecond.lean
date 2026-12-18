module
public import TlsAuthentication.Witness.DriverFrames
public import TlsAuthentication.Witness.DriverFirst
public import TlsAuthentication.Witness.DriverCall
import all TlsAuthentication.Witness.DriverFrames
import all TlsAuthentication.Witness.DriverFirst
import all TlsAuthentication.Witness.ClientRun
import all TlsAuthentication.Witness.Bio
import all tls.Messages.Session
import all tls.Messages.Authentication
import all tls.Connection
import all tls.Connection.Driver
import all tls.Connection.State
import all tls.Records.Keys
import all tls.Records.Input
import all tls.Records.Output
import all tls.ClientComp
import all tls.Client
import all tls.Wire
import all tls.Wire.Presentation
import all tls.Wire.PresentationTheorems
import all tls.Random
import all HostComp
import all Partial
import Init.Data.Range.Lemmas

/-! # Realizing the second half of the protocol trace on the actual BIOs -/
namespace TlsAuthentication.Witness.Site.Driver
open Spec.TlsConn Spec.TlsClient Spec.Tlsext Targets Foundations
open Spec (PartialComp HostComp)
open Handshake (Client address)

attribute [local irreducible] Session.serverHandshakeSecret Session.clientHandshakeSecret
  Session.serverApplicationSecret Session.clientApplicationSecret Direct.session
  Direct.initialSession Spec.Tlsrecord.protect Direct.cvMessage Direct.finishMessage

/-- The client has sent its final flight and has the right application secrets. -/
@[expose] public def Complete (events : List Event) (session : Session) (t : Client) : Prop :=
  t.stage = .connected ∧ t.handshakeDone = true ∧ t.transport.input = [] ∧
    t.transport.output.length = 64 ∧ t.events = events ∧
    t.records.readKeys = some ⟨session.serverApplicationSecret,0⟩ ∧
    t.records.writeKeys = some ⟨session.clientApplicationSecret,0⟩

@[expose] public def sendFinal (c : Session) : Trace :=
  [.action .sendChangeCipherSpec (),.action (.setWriteKeys c.clientHandshakeSecret) (),
    .action (.send [(clientFinished c []).getD []]) (),
    .action (.setReadKeys c.serverApplicationSecret) (),
    .action (.setWriteKeys c.clientApplicationSecret) ()]

variable {cfg : Config} {g : Rng} {r : Receiver} {es : List Event}
  {x : Incoming} {k : Secret} {raw : Bytes}

private theorem final_step (c : Session) (suite : c.suite = Direct.suite)
    (packet : Packet k 3 raw x) (valid : Fits x) (expect : Expects r x (sendFinal c)) :
    Through 1 (atBoundary cfg g es (raw ++ []) (some ⟨k,3⟩) (.handshake r))
      (Complete (es ++ [report x]) c) := by
  let s := atBoundary cfg g es (raw ++ []) (some ⟨k,3⟩) (.handshake r)
  let i := atBoundary cfg g (es ++ [report x]) [] (some ⟨k,3+1⟩) (.handshake r)
  obtain ⟨out,len,seg⟩ := output_segment i c suite rfl rfl
  let t : Client := {i with
    stage := Stage.connected
    transport.output := out
    records.readKeys := some ⟨c.serverApplicationSecret,0⟩
    records.writeKeys := some ⟨c.clientApplicationSecret,0⟩
    records.emptyRecords := 0, records.sentChangeCipherSpec := true}
  have finish : Effect (resume (r.resume x)) i () t := seg.finish expect.2
  have deliver : Effect drainMessages (buffered cfg g es [] (some ⟨k,3+1⟩) r x) () t :=
    pump expect.1 valid finish rfl (.inl rfl)
  obtain ⟨iv,sealed⟩ := packet
  have read := read_cipher env s (k := ⟨k,3⟩) (rest := []) (raw := raw) rfl rfl iv sealed
  exact ⟨t,Records.more (r := r) rfl rfl read append_encrypted deliver (.done rfl),
    rfl,rfl,rfl,len,rfl,rfl,rfl⟩

@[expose] public def remaining (k : Secret) (ee cert cv fin : Incoming) (c : Session) : Trace :=
  .action (.setReadKeys k) () :: .incoming ee :: .incoming cert :: .action .now epoch ::
    .incoming cv :: .incoming fin :: sendFinal c

/-- Each complete record invokes the suspended receiver once. The clock is
read during certificate verification and the sequence number advances
from zero to three before the client changes epochs. -/
public theorem five_records {hello ee cert cv fin : Incoming} {a b d z : Bytes}
    (c : Session) (suite : c.suite = Direct.suite)
    (expect : Expects r hello (remaining k ee cert cv fin c))
    (tag : hello.msg_type = HandshakeType.server_hello)
    (h₁ : Fits hello) (h₂ : Fits ee) (h₃ : Fits cert) (h₄ : Fits cv) (h₅ : Fits fin)
    (p₁ : Packet k 0 a ee) (p₂ : Packet k 1 b cert) (p₃ : Packet k 2 d cv)
    (p₄ : Packet k 3 z fin) :
    Through 5 (waiting cfg g r (Service.clear hello.toHandshake ++ (a ++ (b ++ (d ++ (z ++ []))))))
      (Complete ([hello,ee,cert,cv,fin].map report) c) := by
  refine clear_step (k := k) (y := ee) (xs := .incoming cert :: .action .now epoch ::
    .incoming cv :: .incoming fin :: sendFinal c) tag h₁ expect ?_
  intro q eq
  refine encrypted_step (ops := []) (y := cert)
    (xs := .action .now epoch :: .incoming cv :: .incoming fin :: sendFinal c)
    p₁ h₂ eq (fun _ => .nil) ?_
  intro q' eq'
  refine encrypted_step (ops := [.action .now epoch]) (y := cv)
    (xs := .incoming fin :: sendFinal c) p₂ h₃ eq' clock_segment ?_
  intro q'' eq''
  refine encrypted_step (ops := []) (y := fin)
    (xs := sendFinal c) p₃ h₄ eq'' (fun _ => .nil) ?_
  intro q''' eq'''
  exact final_step c suite p₄ h₅ eq'''

private theorem complete_read {ys : Bytes} {t : Client}
    (run : Effect (receiveRecords .handshake) (waiting cfg g r ys) () t)
    (connected : t.stage = .connected) :
    Effect continueHandshake (waiting cfg g r ys) () t := by
  apply first_continue rfl
  unfold receiveHandshake
  refine Effect.bind Effect.get ?_
  refine Effect.bind Effect.get ?_
  refine Effect.bind Effect.get ?_
  refine Effect.bind run ?_
  refine Effect.bind Effect.get ?_
  simp only [connected,Bool.false_and,Bool.false_eq_true,↓reduceIte]
  rfl

/-- Feeding a nonempty flight clears exhaustion. The next connect clears
WANT_READ and starts at exactly the waiting state used by the record proof. -/
public theorem second_connect {ys : Bytes} {events : List Event} {c : Session}
    (ω : Tape) (bs : Bytes) (len : ys.length = 616)
    (done : Through 5 (waiting cfg g r ys) (Complete events c)) :
    ∃ t, Handshake.connectAt ω 4 (Handshake.fed (mid cfg g r bs) ys) =
      (.done (t,.ret 1),0) ∧ Complete events c t := by
  obtain ⟨t,path,ok⟩ := done
  have fuel : 5 ≤ (waiting cfg g r ys).transport.input.length := by
    change 5 ≤ ys.length
    omega
  have read := complete_read (path.run fuel) ok.1
  have ready : { Handshake.fed (mid cfg g r bs) ys with status := {} } = waiting cfg g r ys := by
    have ne : ys.isEmpty = false := List.isEmpty_eq_false_iff.mpr (by intro e; rw [e] at len; contradiction)
    simp only [Handshake.fed,Bio.appendInput,Bio.emptyOutput,mid,ne,Bool.and_false,List.nil_append]
    rfl
  refine ⟨t,?_,ok⟩
  rw [connect_result ω 4 (.inr ⟨r,rfl⟩) (by rw [ready]; exact read : Effect _ _ () t),
    ok.2.1,ite_eq_left rfl]

end TlsAuthentication.Witness.Site.Driver
