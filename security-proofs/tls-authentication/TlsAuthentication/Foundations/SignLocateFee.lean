module

public import TlsAuthentication.Foundations.SignStagePins
import all TlsAuthentication.Foundations.SignStagePins
import all TlsAuthentication.Foundations.SignBitsClamp
import all TlsAuthentication.Foundations.CaGateCharge
import all TlsAuthentication.Foundations.CaSourceCost
import all TlsAuthentication.Foundations.LookupGates

/-!
# Charging an arbitrary suffix on the shared register file

In the suffix, replace excessively large reads by a common out-of-range
address. This preserves every register value even when the input length
depends on the sample. The prefix retains its original operand costs.
-/

namespace TlsAuthentication.Foundations.Signatures.Order.SignPacket
open Targets Circuit Authority.Lookup
open Authority.Packet.Fragments (fee)
open Authority.Machine (gate_count_fee)

variable {A : Type} {input : A → Bits} {base tail : Code} {n : Nat}

public theorem clean_append (low : 2^24 ≤ n)
    (width : ∀ u, (input u).length ≤ n*n) (room : base.length + tail.length ≤ n*n) :
    ∃ rest : Code, rest.length = tail.length ∧ fee rest ≤ 2 * tail.length * (4*n.log2 + 13) ∧
      ∀ u, gates (input u) (base ++ rest) = gates (input u) (base ++ tail) := by
  refine ⟨BitsTest.clean (BitsTest.cap n) tail,by rw [BitsTest.clean,List.length_map],?_,?_⟩
  · apply Nat.le_trans (Observed.clipped_fee _ _)
    exact Nat.mul_le_mul_left _ (Nat.le_trans (BitsTest.height low) (by omega))
  intro u
  have space : (gates (input u) base).length + tail.length ≤ BitsTest.cap n := by
    rw [Observed.produced,BitsTest.cap]
    have := width u
    omega
  have append (c : Code) : gates (input u) (base ++ c) =
      Authority.Lookup.run (gates (input u) base) c := run_append _ _ _
  rw [append,append]
  exact (BitsTest.same_run _ _ space).1

private theorem priced (width : ∀ u, (input u).length ≤ 2^40 * 2^40)
    (paid : fee base ≤ 675*2^40) (short : tail.length ≤ 11000000000) :
    ∃ rest : Code, rest.length = tail.length ∧ fee (base ++ rest) ≤ fee base + 346*tail.length ∧
      ∀ u, gates (input u) (base ++ rest) = gates (input u) (base ++ tail) := by
  have count := gate_count_fee base
  obtain ⟨rest,len,price,same⟩ := clean_append (n := 2^40) (by decide +kernel) width
    (base := base) (tail := tail) (by omega)
  rw [show (2^40 : Nat).log2 = 40 by decide +kernel] at price
  exact ⟨rest,len,by rw [Authority.Packet.Fragments.fee_append]; omega,same⟩

public theorem clean_priced (width : ∀ u, (input u).length ≤ 2^40 * 2^40)
    (paid : fee base ≤ 675*2^40) (short : tail.length ≤ 11000000000) :
    ∃ rest : Code, rest.length = tail.length ∧ fee (base ++ rest) ≤ 679*2^40 ∧
      ∀ u, gates (input u) (base ++ rest) = gates (input u) (base ++ tail) := by
  obtain ⟨rest,len,bill,same⟩ := priced width paid short
  exact ⟨rest,len,by omega,same⟩

public theorem clean_priced_tight (width : ∀ u, (input u).length ≤ 2^40 * 2^40)
    (paid : fee base ≤ 675*2^40) (short : tail.length ≤ 6800000000) :
    ∃ rest : Code, rest.length = tail.length ∧ fee (base ++ rest) ≤ 678*2^40 ∧
      ∀ u, gates (input u) (base ++ rest) = gates (input u) (base ++ tail) := by
  obtain ⟨rest,len,bill,same⟩ := priced (tail := tail) width paid (by omega)
  exact ⟨rest,len,by omega,same⟩

public theorem clean_priced_exact (width : ∀ u, (input u).length ≤ 2^40 * 2^40)
    (paid : fee base ≤ 675*2^40) (short : tail.length ≤ 6200000000) :
    ∃ rest : Code, rest.length = tail.length ∧ fee (base ++ rest) ≤ 677*2^40 ∧
      ∀ u, gates (input u) (base ++ rest) = gates (input u) (base ++ tail) := by
  obtain ⟨rest,len,bill,same⟩ := priced (tail := tail) width paid (by omega)
  exact ⟨rest,len,by omega,same⟩

end TlsAuthentication.Foundations.Signatures.Order.SignPacket
