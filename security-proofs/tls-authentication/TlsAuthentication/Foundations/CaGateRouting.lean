module

public import TlsAuthentication.Foundations.SignRunVector
public import TlsAuthentication.Foundations.SignServiceCircuits
import all TlsAuthentication.Foundations.CaptureWire
import all tls.Wire
import all tls.Wire.Presentation

/-!
# Decoding the service's hello circuit

Read the record boundary and the length-prefixed octets, then parse a
complete handshake with the original codec. The tail reader leaves the
following fields untouched. The standalone reader requires the entire
input to be the canonical encoding of that incoming message.
-/

namespace TlsAuthentication.Foundations.Authority.Machine
open Targets Circuit Spec.TlsConn Spec.Tlsext Spec.Tlsext.Presentation
open Signatures.Order

@[expose] public def readHandshake (raw : Bytes) : Option Handshake :=
  Codec.decodeExact raw

public theorem read_handshake (m : Handshake) :
    readHandshake (Wire.bytes m) = some m :=
  Recorder.decoded m

@[expose] public def readIncomingTail : Bits → Option (Incoming × Bits)
  | [] => none
  | boundary :: bs => do
    let (raw,tail) ← ServiceRun.readOctets bs
    let msg ← readHandshake raw
    pure (⟨msg,boundary⟩,tail)

public theorem read_incoming_tail (m : Incoming) (tail : Bits) :
    readIncomingTail (Cost.incoming m ++ tail) = some (m,tail) := by
  simp only [Cost.incoming,List.cons_append,readIncomingTail,ServiceRun.read_octets,
    read_handshake,Bind.bind,Option.bind,Pure.pure]

@[expose] public def readIncoming (bs : Bits) : Option Incoming := do
  let (m,_) ← readIncomingTail bs
  if bs = Cost.incoming m then some m else none

public theorem read_incoming (m : Incoming) :
    readIncoming (Cost.incoming m) = some m := by
  have exactTail := read_incoming_tail m []
  rw [List.append_nil] at exactTail
  simp only [readIncoming,exactTail,Bind.bind,Option.bind,ite_true]

public theorem read_incoming_iff {bs : Bits} {m : Incoming} :
    readIncoming bs = some m ↔ bs = Cost.incoming m := by
  constructor
  · intro h
    unfold readIncoming at h
    obtain ⟨⟨u,tail⟩,_,found⟩ := Option.bind_eq_some_iff.mp h
    dsimp only at found
    split at found
    · rename_i same
      cases found
      exact same
    contradiction
  rintro rfl
  exact read_incoming _

/-- The chosen draft is implicit in the slot, public input and index.
The circuit sees exactly the input prescribed by Cost.Routing. -/
@[expose] public def gateHello (hello : Cost.Code) (p : PublicInput) (id : Nat)
    (slot : Service.Slot) (random share : Bytes) : Option Incoming :=
  let input := initialBits p ++ natBits id ++ Cost.slotBits slot
  readIncoming (hello.eval (input ++ octets random ++ octets share))

public theorem gate_hello {hello : Cost.Code} {p : PublicInput} {id : Nat}
    {slot : Service.Slot} {random share : Bytes} {m : Incoming}
    (eq : hello.eval (initialBits p ++ natBits id ++ Cost.slotBits slot ++
      octets random ++ octets share) = Cost.incoming m) :
    gateHello hello p id slot random share = some m :=
  read_incoming_iff.mpr eq

end TlsAuthentication.Foundations.Authority.Machine
