module

public import TlsAuthentication.Foundations.SignLocatePrice
import all TlsAuthentication.Foundations.CaSourceCost
import all TlsAuthentication.Foundations.SignBitsLogic
import all TlsAuthentication.Foundations.SignBitsClamp
import all TlsAuthentication.Foundations.SignObsFields

/-!
# Paying for both locating a signature and computing its address

The twelve address bits may use adaptive decision trees. A subsequent
step may still read any of the earlier registers at the same depth, by
shifting its probes past all newly prepended wires.
-/

namespace TlsAuthentication.Foundations.Signatures.Order.SignPacket
open Targets Circuit Authority.Lookup
open Authority.Packet.Fragments (fee)

variable {A : Type} {input : A → Bits} {base tail : Code}

open BitsTest (Bit Simple gatesFor)

private theorem keep_reads {want : A → Bool} {check : A → Prop} {depth : Nat}
    (h : BitsTest.Reads (fun u => gates (input u) base) want depth check) (extra : Code) :
    BitsTest.Reads (fun u => gates (input u) (base ++ extra)) want depth check := by
  induction depth generalizing check with
  | zero => exact h
  | succ depth ih =>
    obtain ⟨j,probe⟩ := h
    have earlier (u : A) : wire (gates (input u) (base ++ extra)) (extra.length + j) =
        wire (gates (input u) base) j := by
      change wire (Authority.Lookup.run (false :: true :: input u) (base ++ extra)) _ = _
      rw [run_append]
      exact wire_after _ _ _
    refine ⟨extra.length + j,fun b => ?_⟩
    simp only [earlier]
    exact ih (probe b)

public theorem keep_simple {cols : List (Bit A)} {depth : Nat}
    (h : Simple (fun u => gates (input u) base) cols depth) (extra : Code) :
    Simple (fun u => gates (input u) (base ++ extra)) cols depth :=
  fun bit member => keep_reads (input := input) (base := base) (h bit member) extra

public theorem locate_tail_bound : 6200000000 + 12 * gatesFor 27 ≤ 11000000000 := by
  decide +kernel

public theorem clean_priced_long (width : ∀ u, (input u).length ≤ 2^40 * 2^40)
    (paid : fee base ≤ 677*2^40) (short : tail.length ≤ 11000000000) :
    ∃ rest : Code, rest.length = tail.length ∧ fee (base ++ rest) ≤ 681*2^40 ∧
      ∀ u, gates (input u) (base ++ rest) = gates (input u) (base ++ tail) := by
  have count := Authority.Machine.gate_count_fee base
  obtain ⟨rest,len,price,same⟩ := clean_append (n := 2^40) (by decide +kernel) width
    (base := base) (tail := tail) (by omega)
  rw [show (2^40 : Nat).log2 = 40 by decide +kernel] at price
  exact ⟨rest,len,by rw [Authority.Packet.Fragments.fee_append]; omega,same⟩

public theorem locate_full_price :
    Observed.Priced Calibration.network Calibration.resources 29 (681*2^40) := by
  unfold Observed.Priced
  decide +kernel

public theorem locate_full_budget {Ω S : Type} {d : Deployment Ω S}
    (network : d.limits = Calibration.network) :
    d.limits.rounds * Observed.questionBill Calibration.resources.endpoint 29 (677*2^40) +
      Observed.answerBill Calibration.resources.endpoint 29 (681*2^40) ≤ Calibration.resources.work := by
  rw [network]
  decide +kernel

end TlsAuthentication.Foundations.Signatures.Order.SignPacket
