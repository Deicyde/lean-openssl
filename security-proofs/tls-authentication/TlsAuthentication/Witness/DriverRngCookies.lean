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

/-! # The three private setup requests, checked against the public checkpoints. -/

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

public theorem draw_cookie1 (c : Bool) :
    ((ticketRng c).draw ⟨address,epoch⟩ .privateDrbg 32).run =
      .pure (some ((cookie1 c).toList,cookieRng1 c)) := by
  apply pure_of_result
  cases c <;> decide +kernel

public theorem draw_cookie2 (c : Bool) :
    ((cookieRng1 c).draw ⟨address,epoch⟩ .privateDrbg 32).run =
      .pure (some ((cookie2 c).toList,cookieRng2 c)) := by
  apply pure_of_result
  cases c <;> decide +kernel

public theorem draw_cookie3 (c : Bool) :
    ((cookieRng2 c).draw ⟨address,epoch⟩ .privateDrbg 32).run =
      .pure (some ((cookie3 c).toList,rng0 c)) := by
  apply pure_of_result
  cases c <;> decide +kernel


end TlsAuthentication.Witness.Site.SampleRun
