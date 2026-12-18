module

public import TlsAuthentication.Witness.DriverRngData
import all TlsAuthentication.Witness.DriverRngData
import all TlsAuthentication.Witness.Grid
import all TlsAuthentication.Witness.ClientRun
import all TlsAuthentication.Witness.SampleRun
import all TlsAuthentication.Witness.Site
import all tls.Random
import all HostComp
import all Partial
import all Init.Data.String.Defs
import all Aes
import all Block
import all CeilDiv
import all Drbg
import all Endian
import all Notation
import all Padding

/-!
# Initial host entropy and ticket draw

The pointwise counter check suffices because the free host API has exactly two
operations. It avoids an equality test on functions. The actual random source
consumes 48 bytes and the clock counter is unchanged.
-/

namespace TlsAuthentication.Witness.Site.SampleRun
open Targets Foundations Handshake Spec.TlsConn
open Spec (HostComp HostOp PartialComp Answers)

set_option maxRecDepth 100000
set_option maxHeartbeats 6000000

private def observed (x : Option (Bytes × Rng) × (HostOp → Nat)) :=
  (x.1, x.2 .clock, x.2 .randomByte)

private theorem observed_inj {x y : Option (Bytes × Rng) × (HostOp → Nat)}
    (h : observed x = observed y) : x = y := by
  have eq := Prod.mk.inj h
  have cnt := Prod.mk.inj eq.2
  apply Prod.ext eq.1
  funext op
  cases op with
  | clock => exact cnt.1
  | randomByte => exact cnt.2

public theorem draw_ticket (c : Bool) :
    ((Rng.empty.draw ⟨address,epoch⟩ .publicDrbg 16).run.runFrom
      (gridHost epoch (sample c).2 0) (fun op => if op = .clock then 1 else 0)) =
      (some ((ticket c).toList,ticketRng c),fun op => if op = .clock then 1 else 48) := by
  apply observed_inj
  cases c <;> decide +kernel

end TlsAuthentication.Witness.Site.SampleRun
