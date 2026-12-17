module

public import TlsAuthentication.Witness.PublicFront
import all Spec
import all tls.Connection
import all tls.Connection.State
import all tls.Messages.Session
import all tls.Events
import all tls.Wire
import all HostComp
import all Partial
import all X509

/-!
# Connecting the real client to the direct-flight responder

The checker runs upstream setup and connect on the original host, retaining
the actual host counters. The two BIO state updates have independent proofs
in Witness.Bio. A successful result certifies a particular server input,
a particular issued reply and an accepted client state. The checker does
not take a server packet or a final state as an argument.
-/

namespace TlsAuthentication.Witness.Site.Handshake
open Targets Foundations Composition Experiment Spec.TlsConn Spec.Tlsext
open Spec (HostComp HostOp Partial)
attribute [local irreducible] law key secret credential Spec.TlsConn.setup Spec.TlsConn.step

public abbrev Client := Spec.TlsConn.State
@[expose] public def address : Vector UInt8 4 := #v[127,0,0,1]

/-- The complete list, including the actual transmitted leaf, in order. -/
@[expose] public def Messages (der : Bytes) (events : List Event) : Prop :=
  ∃ hello leaf, events = [.serverMessage (.serverHello hello),
    .serverMessage .encryptedExtensions, .serverMessage (.certificate [leaf]),
    .serverMessage (.certificateVerify SignatureScheme.ed25519), .serverMessage .finished] ∧
    leaf.encode = der

@[expose] public def messageCheck (der : Bytes) : List Event → Bool
  | [.serverMessage (.serverHello _), .serverMessage .encryptedExtensions,
     .serverMessage (.certificate [leaf]), .serverMessage (.certificateVerify alg),
     .serverMessage .finished] =>
    decide (alg = SignatureScheme.ed25519) && decide (leaf.encode = der)
  | _ => false

private theorem messages_of_check (der : Bytes) (es : List Event)
    (ok : messageCheck der es = true) : Messages der es := by
  unfold messageCheck at ok
  split at ok
  · simp only [Bool.and_eq_true, decide_eq_true_eq] at ok
    obtain ⟨rfl, bytes⟩ := ok
    exact ⟨_, _, rfl, bytes⟩
  · contradiction

/-- Each direction is compared to the secret independently computed by
the server after recording its Finished. This compares the secret bytes. -/
@[expose] public def octets (keys : Option TrafficKeys) : Option Bytes :=
  keys.map fun k => k.secret.secret.toList

@[expose] public def Checked (der : Bytes) (peer : ServerSend) (last : Client) : Prop :=
  last.stage = .connected ∧ last.handshakeDone = true ∧
  last.transport.input = [] ∧ last.transport.output.length = 64 ∧
  Messages der last.events ∧
  let final := peer.beforeFinished.record peer.finished
  octets last.records.readKeys = some final.serverApplicationSecret.secret.toList ∧
  octets last.records.writeKeys = some final.clientApplicationSecret.secret.toList

@[expose] public def finalCheck (der : Bytes) (peer : ServerSend) (last : Client) : Bool :=
  let final := peer.beforeFinished.record peer.finished
  last.handshakeDone && decide (last.transport.input = []) &&
    decide (last.transport.output.length = 64) && messageCheck der last.events &&
    decide (octets last.records.readKeys = some final.serverApplicationSecret.secret.toList) &&
    decide (octets last.records.writeKeys = some final.clientApplicationSecret.secret.toList)

private theorem checked_of_final (der : Bytes) (peer : ServerSend) (last : Client)
    (h : finalCheck der peer last = true) : Checked der peer last := by
  simp only [finalCheck, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨done,empty⟩,len⟩,events⟩,r⟩,w⟩ := h
  refine ⟨?_,done,empty,len,messages_of_check der _ events,r,w⟩
  unfold Spec.TlsConn.State.handshakeDone at done
  cases hs : last.stage <;> simp [hs] at done ⊢

/-- Record the exact number of host random bytes, distinct from the number
of DRBG output bytes. The count is part of the certificate for rerunning
the same steps with arbitrary unused host bytes. -/
@[expose] public def counted {α : Type} (c : HostComp α) (ans : Spec.Answers) : α × Nat :=
  let run := c.runFrom ans (fun _ => 0)
  (run.1, run.2 .randomByte)

@[expose] public def openClient (issue : Issuer) (ω : Tape) :=
  counted ((spec address).setup (profile issue ω.1.1).cfg).run (gridHost epoch ω.2 0)

@[expose] public def connectAt (ω : Tape) (part : Nat) (st : Client) :=
  counted ((spec address).step st .connect).run (gridHost epoch ω.2 part)

/-- The genuine server transaction on the bytes waiting to be drained. -/
@[expose] public def exchange (issue : Issuer) (f : Direct.Front) (ω : Tape) (mid : Client) :=
  Site.receive issue (Direct.responder f) (initial ω.1) 0 mid.transport.output

@[expose] public def fed (mid : Client) (ys : Bytes) :=
  Bio.appendInput (Bio.emptyOutput mid) ys

/-- An explicit path through the unchanged client and server functions.
The two connect calls use host parts 1 and 4, with the BIO calls between. -/
@[expose] public def Accepted (issue : Issuer) (f : Direct.Front) (ω : Tape) : Prop :=
  ∃ st mid next ys op peer last,
    openClient issue ω = (.done st, 48) ∧
    connectAt ω 1 st = (.done (mid, .ret (-1)), 0) ∧
    mid.transport.output.length = 191 ∧
    exchange issue f ω mid = (next, ys, [.sign op, .finish 0 peer]) ∧
    op.sid = 0 ∧ ys.length = 616 ∧
    connectAt ω 4 (fed mid ys) = (.done (last, .ret 1), 0) ∧
    Checked (chain issue ω.1.1).leaf peer last

@[expose] public def check (issue : Issuer) (f : Direct.Front) (ω : Tape) : Bool :=
  match openClient issue ω with
  | (.done st, 48) =>
    match connectAt ω 1 st with
    | (.done (mid, .ret (-1)), 0) =>
      match exchange issue f ω mid with
      | (_, ys, [.sign op, .finish 0 peer]) =>
        match connectAt ω 4 (fed mid ys) with
        | (.done (last, .ret 1), 0) =>
          decide (mid.transport.output.length = 191) && decide (op.sid = 0) &&
            decide (ys.length = 616) && finalCheck (chain issue ω.1.1).leaf peer last
        | _ => false
      | _ => false
    | _ => false
  | _ => false

public theorem sound {issue : Issuer} {f : Direct.Front} {ω : Tape}
    (h : check issue f ω = true) : Accepted issue f ω := by
  unfold check at h
  split at h <;> try contradiction
  rename_i st init
  split at h <;> try contradiction
  rename_i mid first
  split at h <;> try contradiction
  rename_i next ys op peer sent
  split at h <;> try contradiction
  rename_i last second
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨size,sid⟩,length⟩,final⟩ := h
  exact ⟨st, mid, next, ys, op, peer, last, init, first, size, sent, sid, length, second,
    checked_of_final _ _ _ final⟩

end TlsAuthentication.Witness.Site.Handshake
