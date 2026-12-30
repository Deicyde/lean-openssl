module

public import TlsAuthentication.Foundations.SignLocateSlide
import all TlsAuthentication.Foundations.SignBitsFields
import all TlsAuthentication.Foundations.SignOnlineColumns
import all TlsAuthentication.Foundations.SignStageSplit

/-! # Moving every valid byte by a variable displacement -/

namespace TlsAuthentication.Foundations.Signatures.Order.SignPacket
open Targets Circuit Online BitsTest Authority.Lookup
open Observed (merge_reads read_bit constant_bit)
open Authority.Machine (compute_suffix)

variable {Ω S A : Type} {d : Deployment Ω S} {plan : ServicePlan S} {en : Enrollment Ω}
  {q : Resources} {a : d.Attacker} {z : Advice d} {depth w k : Nat}
  {row : A → Supported d plan q a z} {input src : A → Bits} {base tail : Code}
  {f g : A → Nat} {want : A → Bool} {check : A → Prop}

variable {bytes : A → Bytes} {bound : Nat}

private theorem step_size (x k : Nat) :
    x % 2^(k+1) = x % 2^k + (if x.testBit k then 2^k else 0) := by
  rw [Nat.mod_pow_succ,Nat.testBit_eq_decide_div_mod_eq]
  rcases Nat.mod_two_eq_zero_or_one (x/2^k) with h | h <;> simp [h]

private theorem slide_low (width : ∀ u, (bytes u).length ≤ bound)
    (before : Window bytes (fun u => gates (input u) base) (fun _ => 0))
    (addr : Available (fun u => gates (input u) base) w f)
    (n : Nat) (le : n ≤ w) :
    ∃ tail : Code, tail.length ≤ n * (48 * bound) ∧
      Window bytes (fun u => gates (input u) (base ++ tail)) (fun u => f u % 2^n) := by
  induction n with
  | zero =>
    refine ⟨[],Nat.zero_le _,?_⟩
    simpa only [List.append_nil,Nat.pow_zero,Nat.mod_one] using before
  | succ n ih =>
    obtain ⟨part,cost,shifted⟩ := ih (by omega)
    obtain ⟨pin,sel⟩ := keep_word addr part ⟨n,le⟩
    obtain ⟨layer,more,seen⟩ := slide_once width shifted
      (flag := fun u => (f u).testBit n) sel (2^n)
    refine ⟨part ++ layer,?_,?_⟩
    · rw [List.length_append,Nat.succ_mul]
      exact Nat.add_le_add cost more
    rw [← List.append_assoc]
    simp only [step_size]
    exact seen

/-- Each layer either passes all bytes through or removes a power-of-two
prefix. The amount may depend on the input, with a common gate layout. -/
public theorem slide_word (width : ∀ u, (bytes u).length ≤ bound)
    (before : Window bytes (fun u => gates (input u) base) (fun _ => 0))
    (addr : Available (fun u => gates (input u) base) w f) (small : ∀ u, f u < 2^w) :
    ∃ tail : Code, tail.length ≤ w * (48 * bound) ∧
      Window bytes (fun u => gates (input u) (base ++ tail)) f := by
  obtain ⟨rest,len,ok⟩ := slide_low width before addr w (Nat.le_refl _)
  have eq : (fun u => f u % 2^w) = f := funext fun u => Nat.mod_eq_of_lt (small u)
  rw [eq] at ok
  exact ⟨rest,len,ok⟩

end TlsAuthentication.Foundations.Signatures.Order.SignPacket
