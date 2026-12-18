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
# ClientHello entropy requests

The three draws use only the previously instantiated deterministic generators.
Projecting a host computation to a value succeeds only on a pure result.
-/

namespace TlsAuthentication.Witness.Site.SampleRun
open Targets Foundations Handshake Spec.TlsConn
open Spec (HostComp HostOp PartialComp Answers)

set_option maxRecDepth 100000
set_option maxHeartbeats 6000000

private def resultOf : HostComp (Option (Bytes × Rng)) → Option (Bytes × Rng)
  | .pure out => out
  | .call .. => none

private theorem pure_of_result {x : HostComp (Option (Bytes × Rng))} {v : Bytes × Rng}
    (h : resultOf x = some v) : x = .pure (some v) := by
  cases x with
  | pure z => exact congrArg HostComp.pure h
  | call _ _ => contradiction

public theorem draw_rand (c : Bool) :
    ((rng0 c).draw ⟨address,epoch⟩ .publicDrbg 32).run =
      .pure (some ((rand32 c).toList,rng1 c)) := by
  apply pure_of_result
  cases c <;> decide +kernel

public theorem draw_sid (c : Bool) :
    ((rng1 c).draw ⟨address,epoch⟩ .publicDrbg 32).run =
      .pure (some ((sid32 c).toList,rng2 c)) := by
  apply pure_of_result
  cases c <;> decide +kernel

public theorem draw_priv (c : Bool) :
    ((rng2 c).draw ⟨address,epoch⟩ .privateDrbg 32).run =
      .pure (some ((priv32 c).toList,rng3 c)) := by
  apply pure_of_result
  cases c <;> decide +kernel


end TlsAuthentication.Witness.Site.SampleRun
