module

public import TlsAuthentication.Foundations.TranscriptSelect
import all TlsAuthentication.Foundations.TranscriptSelect
import all TlsAuthentication.Foundations.TranscriptPacket
import all TlsAuthentication.Foundations.MoveTable
import all TlsAuthentication.Foundations.Lookup
import all TlsAuthentication.Foundations.LookupProject
import all TlsAuthentication.Foundations.Extract

/-!
# Transcript replay costs under row restrictions

Discarding rows cannot increase either the number of distinct active
inputs or the largest encoded packet. In particular only keys of the
challenge width need to be compiled, even if the cell contains others.
-/

namespace TlsAuthentication.Foundations.Generator.Machine
open Targets Circuit Composition Origins.TranscriptReplay
open Authority
open scoped Classical

variable {Ω : Type} {law : Law Ω} {P Q : Ω → Prop}

private theorem peak_le (sub : ∀ u, P u → Q u) (key f) :
    peak law P key f ≤ peak law Q key f := by
  unfold peak
  induction law.weights with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    simp only [List.map_cons,List.foldr_cons]
    by_cases keep : P x.1
    · rw [ite_eq_left keep,ite_eq_left (sub _ keep)]
      omega
    · rw [ite_eq_right keep]; omega

private theorem count_le (sub : ∀ u, P u → Q u) (key : Ω → Bytes) :
    (Oracle.Packed.keys law (input P key) P).length ≤
      (Oracle.Packed.keys law (input Q key) Q).length := by
  apply (ReplayTable.rowKeys_nodup law (input P key) (fun u _ => P u)).length_le_of_subset
  intro bits mem
  obtain ⟨u,hu,eq,yes⟩ := (Oracle.Packed.mem_keys law (input P key) P).mp mem
  refine (Oracle.Packed.mem_keys law (input Q key) Q).mpr ⟨u,hu,?_,sub _ yes⟩
  rw [← eq,input,input,ite_eq_left yes,ite_eq_left (sub _ yes)]

private theorem price_le {w m n a b : Nat} (out : m ≤ n) (count : a ≤ b) :
    Oracle.Packed.price w m a ≤ Oracle.Packed.price w n b := by
  refine Nat.le_trans (Oracle.Packed.price_mono count) ?_
  let k := min w (b-1)
  have gates : Lookup.gateCount k m b ≤ Lookup.gateCount k n b :=
    Nat.add_le_add_left (Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 8 out)) _
  exact Nat.add_le_add
    (Lookup.addressCost_mono (Nat.mul_le_mul_left 2 gates)
      (Nat.add_le_add_right (Nat.add_le_add_right gates w) 2))
    (Lookup.addressCost_mono (Nat.mul_le_mul_left 8 out) gates)

private theorem packet_le {w m n a b : Nat} (out : m ≤ n) (count : a ≤ b) :
    Oracle.Packet.cost w m a ≤ Oracle.Packet.cost w n b := by
  have header : Oracle.Packet.header m ≤ Oracle.Packet.header n := by
    apply Nat.succ_le_succ
    by_cases zero : m = 0
    · rw [zero]; exact Nat.zero_le _
    exact (Nat.le_log2 (by omega : n ≠ 0)).mpr (Nat.le_trans (Nat.log2_self_le zero) out)
  exact Nat.add_le_add_right (Nat.add_le_add
    (price_le (Nat.add_le_add header out) count)
    (Extract.Replay.bits_mono (Nat.mul_le_mul_left 8 header))) _

public theorem work_mono (sub : ∀ u, P u → Q u) (key : Ω → Bytes) (f : Bytes → Fields) :
    work law P key f ≤ work law Q key f := by
  have cost_le (g : Bytes → Bytes) : cost law P key g ≤ cost law Q key g :=
    packet_le (peak_le sub key g) (count_le sub key)
  exact Nat.add_le_add (Nat.add_le_add_right (cost_le _) _) (Nat.add_le_add (cost_le _) (cost_le _))

end TlsAuthentication.Foundations.Generator.Machine
