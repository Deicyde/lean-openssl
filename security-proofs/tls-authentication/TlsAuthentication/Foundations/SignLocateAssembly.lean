module

public import TlsAuthentication.Foundations.SignLocateGeneral
public import TlsAuthentication.Foundations.SignGatesAssembly

/-!
# Feeding recovered handshake data into the calibrated signing reductions

The construction still needs a fixed simulation producing the protected
handshake plaintext, and the remaining digest and index calculations.
The charging proof accounts for the entire terminal reader in both cases.
-/

namespace TlsAuthentication.Conditional
open Targets Foundations Spec.TlsConn
open Foundations.Signatures.Order.SignPacket (Readable need_from_flight)
open Foundations.Generator.Machine (OmissionRead FullRead omission_read session_all_draws)

variable {Ω S : Type} {d : Deployment Ω S} {plan : ServicePlan S} {en : Enrollment Ω}
  {e : Advantages} {v : VerifiedImplementation d.address}

public theorem remaining_of_flight_reader (env : Environment d plan en Calibration.resources)
    (network : d.limits = Calibration.network)
    (ca : Authority.Machine.Readers env)
    (build : ∀ flag, Readable d plan en e.signature flag)
    (digest : ∀ a, OmissionRead env a)
    (channel : ∀ a, FullRead env a e) :
    Remaining d plan en v Calibration.resources e := by
  refine ⟨origins d plan,recording d,?_,?_,?_,?_⟩
  · intro _ game errors _ hr
    exact Authority.Machine.authorization_readers env errors game v hr ca
  · intro _ game _ hr
    exact Signatures.Credit.signature env v hr
      (need_from_flight env network game (build false))
  · intro _ _ gen game hash _ hr pki
    exact Signatures.Credit.transcript env pki hr
      (need_from_flight env network game (build true))
      (omission_read env gen hash digest)
  · intro _ errors gen hash exchange schedule finished record _ hr
    exact session_all_draws env errors gen hash exchange schedule finished record v hr channel

public theorem risk_of_flight_reader (env : Environment d plan en Calibration.resources)
    (network : d.limits = Calibration.network)
    (games : Primitives d plan en Calibration.resources e)
    (small : (budget d v plan Calibration.resources e).total ≤ maxRisk)
    (ca : Authority.Machine.Readers env)
    (build : ∀ flag, Readable d plan en e.signature flag)
    (digest : ∀ a, OmissionRead env a) (channel : ∀ a, FullRead env a e) :
    ∃ r : Recorder, Security d v r (budget d v plan Calibration.resources e) ∧
      ∀ a, d.game.strongRisk v.impl r a ≤ maxRisk :=
  risk_from_six (remaining_of_flight_reader env network ca build digest channel) env games small

end TlsAuthentication.Conditional
