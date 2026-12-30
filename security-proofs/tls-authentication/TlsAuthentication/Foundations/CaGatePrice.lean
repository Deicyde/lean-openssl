module

public import TlsAuthentication.Foundations.CaSourceCost
public import TlsAuthentication.Foundations.SignBitsClamp
import all TlsAuthentication.Foundations.CaSourceCost
import all TlsAuthentication.Foundations.SignOnlineAddress
import all TlsAuthentication.Foundations.Lookup
import all TlsAuthentication.Foundations.Extract

/-!
# Charging a shared circuit prefix at its measured address cost

Clipping never increases an operand's encoded length. Apply the usual
round estimate to the suffix and output fields, replacing its operand
count header with the one for the full round.
-/

namespace TlsAuthentication.Foundations.Authority.Machine
open Targets Circuit Signatures.Order Signatures.Order.Registers Packet.Fragments

variable {r : Round} {n count extra : Nat} {first rest : List (Nat × Nat)}

private theorem clean_fee (b : Nat) (code : List (Nat × Nat)) :
    fee (BitsTest.clean b code) ≤ fee code := by
  induction code with
  | nil => exact Nat.le_refl _
  | cons g rest ih =>
    simp only [fee,operands,BitsTest.clean,List.map_cons,List.flatMap_cons,List.cons_append,
      List.nil_append,List.sum_cons] at ih ⊢
    exact Nat.add_le_add (Extract.Replay.bits_mono (Nat.min_le_right _ _))
      (Nat.add_le_add (Extract.Replay.bits_mono (Nat.min_le_right _ _)) ih)

private theorem code_size (b : Nat) (code : List (Nat × Nat)) :
    indicesSize ((BitsTest.clean b code).flatMap (fun p => [p.1,p.2])) =
      (natBits (2*code.length)).length + fee (BitsTest.clean b code) := by
  rw [indicesSize,Lookup.operand_length,BitsTest.clean,List.length_map]
  rfl

public theorem trim_prefix_exact (low : 2^24 ≤ n) (eq : r.code = first ++ rest)
    (tail : rest.length ≤ extra) (parts : BitsTest.fields r ≤ count) :
    (BitsTest.clip (BitsTest.cap n) r).size + (natBits (2*rest.length)).length ≤
      fee first + BitsTest.bill n extra count + (natBits (2*r.code.length)).length := by
  have price := BitsTest.trim_size (r := {r with code := rest}) low tail parts
  have prefixPrice := clean_fee (BitsTest.cap n) first
  have split : fee (BitsTest.clean (BitsTest.cap n) r.code) =
      fee (BitsTest.clean (BitsTest.cap n) first) + fee (BitsTest.clean (BitsTest.cap n) rest) := by
    rw [eq,BitsTest.clean,List.map_append,fee_append]
    rfl
  simp only [Round.size,BitsTest.clip,code_size,split] at price ⊢
  omega

public theorem trim_prefix (low : 2^24 ≤ n) (eq : r.code = first ++ rest)
    (tail : rest.length ≤ extra) (parts : BitsTest.fields r ≤ count)
    (bounded : r.code.length ≤ n*n) :
    (BitsTest.clip (BitsTest.cap n) r).size ≤
      fee first + BitsTest.bill n extra count + (4*n.log2+8) := by
  have price := trim_prefix_exact low eq tail parts
  have hi := Nat.le_trans (Extract.Replay.bits_mono
    (show 2*r.code.length ≤ BitsTest.cap n by unfold BitsTest.cap; omega)) (BitsTest.height low)
  have lo := Online.bits (2*rest.length)
  omega

end TlsAuthentication.Foundations.Authority.Machine
