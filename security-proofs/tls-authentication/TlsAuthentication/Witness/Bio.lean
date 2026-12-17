module

public import TlsAuthentication.Witness.Site
import all Spec
import all tls.Connection
import all tls.Connection.State
import all HostComp
import all Partial

/-!
# Exact memory BIO calls in the reference execution

The state, host and call index are arbitrary. The formulas describe all
state fields via structure updates, including the input exhaustion bit.
-/
namespace TlsAuthentication.Witness.Bio
open Targets Composition Spec.TlsConn

@[expose] public def emptyOutput (s : State) : State :=
  {s with transport.output := []}

@[expose] public def appendInput (s : State) (bs : Bytes) : State :=
  {s with transport.input := s.transport.input ++ bs
          transport.inputExhausted := s.transport.inputExhausted && bs.isEmpty}

variable (addr : Vector UInt8 4) (host : Spec.Host) (k : Nat) (s : State)

/-- The driver appends every submitted byte, even for an already occupied
input buffer. An empty write preserves the previous exhaustion bit. -/
public theorem feed (bs : Bytes) :
    stepAt (spec addr) host k s (.bioWrite bs) =
      .done (appendInput s bs, .ret bs.length) := by rfl

/-- A request for zero bytes succeeds immediately, including on an empty BIO. -/
public theorem drain_zero :
    stepAt (spec addr) host k s (.bioRead 0) = .done (s, .retBytes 0 []) := by rfl

/-- A positive request on an empty output gives the OpenSSL retry return. -/
public theorem read_empty (n : Nat) (empty : s.transport.output = []) :
    stepAt (spec addr) host k s (.bioRead (n+1)) = .done (s, .retBytes (-1) []) := by
  rcases s with ⟨cfg, rng, stage, ⟨input, exhausted, output⟩, records, received, alerts, status, events⟩
  change output = [] at empty
  subst output
  rfl

/-- The exact prefix and residual buffer for any positive read size. -/
public theorem read_nonempty (n : Nat) (nonempty : s.transport.output ≠ []) :
    let bs := s.transport.output.take (n+1)
    stepAt (spec addr) host k s (.bioRead (n+1)) =
      .done ({s with transport.output := s.transport.output.drop (n+1)}, .retBytes bs.length bs) := by
  rcases s with ⟨cfg, rng, stage, ⟨input, exhausted, output⟩, records, received, alerts, status, events⟩
  change output ≠ [] at nonempty
  cases output with
  | nil => exact False.elim (nonempty rfl)
  | cons _ _ => rfl

public theorem drain_empty (empty : s.transport.output = []) :
    stepAt (spec addr) host k s (.bioRead 65535) = .done (s, .retBytes (-1) []) :=
  read_empty addr host k s 65534 empty

/-- The selected relay drains an entire nonempty flight in one call if it fits. -/
public theorem drain (nonempty : s.transport.output ≠ []) (fits : s.transport.output.length ≤ 65535) :
    stepAt (spec addr) host k s (.bioRead 65535) =
      .done (emptyOutput s, .retBytes s.transport.output.length s.transport.output) := by
  have h := read_nonempty addr host k s 65534 nonempty
  dsimp only at h
  rw [List.take_of_length_le fits, List.drop_eq_nil_of_le fits] at h
  exact h

end TlsAuthentication.Witness.Bio
