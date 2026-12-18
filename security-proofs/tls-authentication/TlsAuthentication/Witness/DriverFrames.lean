module
public import TlsAuthentication.Witness.DriverMessage
public import TlsAuthentication.Witness.DriverPackets
public import TlsAuthentication.Witness.DriverOutput
import all TlsAuthentication.Witness.DriverActions
import all TlsAuthentication.Witness.DriverLoop
import all TlsAuthentication.Witness.DriverMessage
import all TlsAuthentication.Witness.Flight
import all tls.Messages.Session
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

/-! # Executing the clear and encrypted record transitions -/
namespace TlsAuthentication.Witness.Site.Driver
open Spec.TlsConn Spec.TlsClient Spec.Tlsext Targets Foundations
open Spec (PartialComp HostComp)
open Handshake (Client address)

/-- A message with one of the five precise tag and length pairs used
by this server passes the upstream per-type length limit. -/
public theorem fits {x : Incoming} (ends : x.endsRecord = true)
    (sizes : (x.msg_type, x.body.items.length) ∈
      [(HandshakeType.server_hello,118),(HandshakeType.encrypted_extensions,2),
       (HandshakeType.certificate,283),(HandshakeType.certificate_verify,68),
       (HandshakeType.finished,32)]) : Fits x := by
  refine ⟨ends,?_,?_⟩
  · rw [Direct.bytes_length]
    change 4 + x.body.items.length ≤ _
    simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at sizes
    unfold Spec.Tlsrecord.maxPlaintextLength
    omega
  · simp only [List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at sizes
    rcases sizes with ⟨tag,len⟩|⟨tag,len⟩|⟨tag,len⟩|⟨tag,len⟩|⟨tag,len⟩ <;>
      rw [tag,len] <;> exact ⟨_,rfl,by decide +kernel⟩

@[expose] public def waiting (cfg : Config) (g : Rng) (r : Receiver) (input : Bytes) : Client :=
  {cfg,rng := g,stage := .handshake r,transport.input := input}

@[expose] public def Through (n : Nat) (s : Client) (P : Client → Prop) : Prop :=
  ∃ t, Records n s t ∧ P t

variable {cfg : Config} {g : Rng} {r : Receiver} {x y : Incoming} {es : List Event}
  {rest raw : Bytes} {k : Secret} {seq : UInt64} {n : Nat} {P : Client → Prop} {xs : Trace}

private theorem added (s : Client) (x : Incoming) :
    Effect (buffer (Wire.bytes x.toHandshake)) s ()
      { s with
        received.handshakeBytes := s.received.handshakeBytes ++ Wire.bytes x.toHandshake
        records.version := if (s.received.handshakeBytes ++ Wire.bytes x.toHandshake).length ≥ 4 &&
          (s.received.handshakeBytes ++ Wire.bytes x.toHandshake).head? == some HandshakeType.server_hello
          then ProtocolVersion.tls1_2 else s.records.version
        received.messagePosition := match s.received.messagePosition with
          | .headerHeld => if (Wire.bytes x.toHandshake).isEmpty then .headerHeld else .outside
          | position => position
        alerts.ignoredAlerts := if (Wire.bytes x.toHandshake).isEmpty then s.alerts.ignoredAlerts else 0
      } := by rfl

public theorem clear_step (tag : x.msg_type = HandshakeType.server_hello) (valid : Fits x)
    (expect : Expects r x (.action (.setReadKeys k) () :: .incoming y :: xs))
    (next : ∀ q, Expects q y xs → Through n
      (atBoundary cfg g [report x] rest (some ⟨k,0⟩) (.handshake q)) P) :
    Through (n+1) (waiting cfg g r (Service.clear x.toHandshake ++ rest)) P := by
  let s := waiting cfg g r (Service.clear x.toHandshake ++ rest)
  let b := atBoundary cfg g [report x] rest none (.handshake r)
  have act : Segment [.action (.setReadKeys k) ()] b
      (atBoundary cfg g [report x] rest (some ⟨k,0⟩) (.handshake r)) :=
    .act (by rfl) .nil
  obtain ⟨q,more,run⟩ := act.wait (x := y) (xs := xs) expect.2
  obtain ⟨t,tail,goal⟩ := next q more
  have deliver : Effect drainMessages (buffered cfg g [] rest none r x) ()
      (atBoundary cfg g [report x] rest (some ⟨k,0⟩) (.handshake q)) :=
    pump expect.1 valid run rfl (.inr ⟨q,rfl⟩)
  have ne : Wire.bytes x.toHandshake ≠ [] := by simp [Wire.bytes,Wire.frame]
  have read := read_clear env s (rest := rest) rfl rfl ne valid.2.1
  refine ⟨t,Records.more (r := r) rfl rfl read ?_ deliver tail,goal⟩
  have head : (Wire.bytes x.toHandshake).head? = some HandshakeType.server_hello := by
    change some x.msg_type = _
    rw [tag]
  have len : (Wire.bytes x.toHandshake).length ≥ 4 := by rw [Direct.bytes_length]; omega
  have test : ((Wire.bytes x.toHandshake).length ≥ 4 &&
      (Wire.bytes x.toHandshake).head? == some HandshakeType.server_hello) = true := by
    simp [head,len]
  have h := added (consume s rest none) x
  simp only [consume,s,waiting,List.nil_append,test,↓reduceIte] at h
  exact h

private theorem append_encrypted :
    Effect (buffer (Wire.bytes x.toHandshake))
      (consume (atBoundary cfg g es (raw ++ rest) (some ⟨k,seq⟩) (.handshake r))
        rest (some ⟨k,seq+1⟩)) () (buffered cfg g es rest (some ⟨k,seq+1⟩) r x) := by
  let flag := (decide ((Wire.bytes x.toHandshake).length ≥ 4) &&
      (Wire.bytes x.toHandshake).head? == some HandshakeType.server_hello)
  let t := buffered cfg g es rest (some ⟨k,seq+1⟩) r x
  have h : Effect (buffer (Wire.bytes x.toHandshake))
      (consume (atBoundary cfg g es (raw ++ rest) (some ⟨k,seq⟩) (.handshake r))
        rest (some ⟨k,seq+1⟩)) ()
      {t with records.version := if flag then ProtocolVersion.tls1_2 else ProtocolVersion.tls1_2} := by
    rfl
  have same : (if flag then ProtocolVersion.tls1_2 else ProtocolVersion.tls1_2) =
      ProtocolVersion.tls1_2 := by cases flag <;> rfl
  rw [same] at h
  exact h

public theorem encrypted_step {ops : Trace} (packet : Packet k seq raw x) (valid : Fits x)
    (expect : Expects r x (ops ++ .incoming y :: xs))
    (actions : ∀ i, Segment ops i i)
    (next : ∀ q, Expects q y xs → Through n
      (atBoundary cfg g (es ++ [report x]) rest (some ⟨k,seq+1⟩) (.handshake q)) P) :
    Through (n+1) (atBoundary cfg g es (raw ++ rest) (some ⟨k,seq⟩) (.handshake r)) P := by
  let s := atBoundary cfg g es (raw ++ rest) (some ⟨k,seq⟩) (.handshake r)
  let b := atBoundary cfg g (es ++ [report x]) rest (some ⟨k,seq+1⟩) (.handshake r)
  obtain ⟨q,more,run⟩ := (actions b).wait expect.2
  obtain ⟨t,tail,goal⟩ := next q more
  have deliver : Effect drainMessages (buffered cfg g es rest (some ⟨k,seq+1⟩) r x) ()
      (atBoundary cfg g (es ++ [report x]) rest (some ⟨k,seq+1⟩) (.handshake q)) :=
    pump expect.1 valid run rfl (.inr ⟨q,rfl⟩)
  obtain ⟨iv,sealed⟩ := packet
  have read := read_cipher env s (k := ⟨k,seq⟩) (rest := rest) (raw := raw) rfl rfl iv sealed
  exact ⟨t,Records.more (r := r) rfl rfl read append_encrypted deliver tail,goal⟩

public theorem clock_segment (s : Client) : Segment [.action .now epoch] s s :=
  .act (by rfl) .nil

end TlsAuthentication.Witness.Site.Driver
