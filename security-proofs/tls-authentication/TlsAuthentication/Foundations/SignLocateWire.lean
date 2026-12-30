module

public import TlsAuthentication.Foundations.SignPacketHeader
public import TlsAuthentication.Foundations.SignStageSplit
public import TlsAuthentication.Foundations.CaGateTail
import all TlsAuthentication.Foundations.SignBitsFields
import all TlsAuthentication.Foundations.SignOnlineColumns
import all TlsAuthentication.Foundations.SignStageSplit

/-! # Following a variable byte address in a shared register file -/

namespace TlsAuthentication.Foundations.Signatures.Order.SignPacket
open Targets Circuit Online BitsTest Authority.Lookup
open Observed (merge_reads read_bit constant_bit)
open Authority.Machine (compute_suffix)

variable {Ω S A : Type} {d : Deployment Ω S} {plan : ServicePlan S} {en : Enrollment Ω}
  {q : Resources} {a : d.Attacker} {z : Advice d} {depth w k : Nat}
  {row : A → Supported d plan q a z} {input src : A → Bits} {base tail : Code}
  {f g : A → Nat} {want : A → Bool} {check : A → Prop}

public theorem keep_wire (input : A → Bits) (base tail : Code) (u : A) (j : Nat) :
    wire (gates (input u) (base ++ tail)) (tail.length+j) = wire (gates (input u) base) j :=
  (congrArg (fun ys => wire ys (tail.length+j)) (run_append (false :: true :: input u)
    base tail)).trans (wire_after _ _ _)

public theorem keep_word (h : Online.Available (fun u => gates (input u) base) w f)
    (extra : Code) :
    Online.Available (fun u => gates (input u) (base ++ extra)) w f := by
  intro j
  obtain ⟨pin,hp⟩ := h j
  exact ⟨extra.length + pin,fun u => (keep_wire _ _ _ _ _).trans (hp u)⟩

public theorem keep_bytes (h : Material row (fun u => gates (input u) base)) (extra : Code) :
    Material row (fun u => gates (input u) (base ++ extra)) := by
  intro j b
  obtain ⟨pin,hp⟩ := h j b
  exact ⟨extra.length + pin,fun u le => (keep_wire _ _ _ _ _).trans (hp u le)⟩

public theorem widen_word (h : Online.Available (fun u => gates (input u) base) w f)
    (size : ∀ u, f u < 2^w) (k : Nat) :
    Online.Available (fun u => gates (input u) base) k f := by
  intro j
  by_cases lo : j.val < w
  · exact h ⟨j.val,lo⟩
  refine ⟨base.length,fun u => ?_⟩
  rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (size u)
    (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt lo)))]
  exact wire_after (false :: true :: input u) base 0

/-- Each possible address selects one further wire. Only samples for
which the caller needs this output bit constrain the read. -/
public theorem probe_after (addr : Online.Available src w f) (size : ∀ u, f u < 2^w)
    (select : ∀ n, ∃ j, ∀ u, check u → f u = n → wire (src u) j = want u) :
    BitsTest.Reads src want (w+1) check := by
  obtain ⟨pins,decoded⟩ := Online.word addr size
  have len : pins.toList.length = w := Vector.length_toList
  rw [Nat.add_comm w,← len]
  apply merge_reads
  intro bs
  obtain ⟨j,hj⟩ := select (bs.foldr (fun b n => 2*n + if b then 1 else 0) 0)
  refine read_bit j (by decide) ?_
  intro u hu
  exact hj u hu.1 (by rw [← decoded u,Observed.read_pins,hu.2])

public theorem probe_byte (material : Material row src)
    (addr : Online.Available src w f) (size : ∀ u, f u < 2^w)
    (pos : Nat → Nat) (b : Fin 8)
    (h : ∀ u, check u → pos (f u) < (raw (row u)).length ∧
      ((raw (row u))[pos (f u)]?.getD 0).toNat.testBit b.val = want u) :
    BitsTest.Reads src want (w+1) check := by
  apply probe_after addr size
  intro n
  obtain ⟨pin,hp⟩ := material (pos n) b
  refine ⟨pin,fun u hu e => ?_⟩
  subst n
  exact (hp u (h u hu).1).trans (h u hu).2

end TlsAuthentication.Foundations.Signatures.Order.SignPacket
