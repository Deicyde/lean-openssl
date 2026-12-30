module

public import TlsAuthentication.Foundations.SignLocateFee
public import TlsAuthentication.Foundations.SignGatesCompile
import all TlsAuthentication.Foundations.CaSourceCost
import all TlsAuthentication.Foundations.SignBitsLogic
import all TlsAuthentication.Foundations.SignBitsClamp
import all TlsAuthentication.Foundations.SignObsFields

/-!
# Paying for the terminal location circuit

The final instruction may extend its wired prefix with a locator.
The query instructions can retain the original wired prefix budget.
-/

namespace TlsAuthentication.Foundations.Signatures.Order.SignPacket
open Targets Circuit Authority.Lookup
open Authority.Packet.Fragments (fee)

variable {A : Type} {input : A → Bits} {base tail : Code}

public theorem clean_priced_wired (width : ∀ u, (input u).length ≤ 2^40 * 2^40)
    (paid : fee base ≤ 677*2^40) (short : tail.length ≤ 6200000000) :
    ∃ rest : Code, rest.length = tail.length ∧ fee (base ++ rest) ≤ 679*2^40 ∧
      ∀ u, gates (input u) (base ++ rest) = gates (input u) (base ++ tail) := by
  have count := Authority.Machine.gate_count_fee base
  obtain ⟨rest,len,price,same⟩ := clean_append (n := 2^40) (by decide +kernel) width
    (base := base) (tail := tail) (by omega)
  rw [show (2^40 : Nat).log2 = 40 by decide +kernel] at price
  exact ⟨rest,len,by rw [Authority.Packet.Fragments.fee_append]; omega,same⟩

public theorem locate_price :
    Observed.Priced Calibration.network Calibration.resources 29 (679*2^40) := by
  unfold Observed.Priced
  decide +kernel

public theorem locate_budget {Ω S : Type} {d : Deployment Ω S}
    (network : d.limits = Calibration.network) :
    d.limits.rounds * Observed.questionBill Calibration.resources.endpoint 29 (677*2^40) +
      Observed.answerBill Calibration.resources.endpoint 29 (679*2^40) ≤ Calibration.resources.work := by
  rw [network]
  decide +kernel

end TlsAuthentication.Foundations.Signatures.Order.SignPacket
