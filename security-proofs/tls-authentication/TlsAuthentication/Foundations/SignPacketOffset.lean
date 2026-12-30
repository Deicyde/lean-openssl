module

public import TlsAuthentication.Foundations.SignPacketTag
public import TlsAuthentication.Foundations.SignBitsConflict
import all tls.Wire
import all tls.Wire.Presentation

/-!
# Locating a signature at a variable byte offset

The three preceding handshake frames contribute at most 26 address
bits, independently of record fragmentation. A common circuit may
also expose a shorter set of pins distinguishing the actual offsets.
-/

namespace TlsAuthentication.Foundations.Signatures.Order.SignPacket
open Targets Circuit Online BitsTest Spec.Tlsext Spec.Tlsext.Presentation

variable {Ω S A : Type} {d : Deployment Ω S} {plan : ServicePlan S}
  {en : Enrollment Ω} {q : Resources} {a : d.Attacker} {z : Advice d}
  {row : A → Supported d plan q a z} {src : A → Bits} {depth : Nat}

private theorem frame_bound (m : Handshake) :
    (Wire.bytes m).length ≤ 2^24 + 3 := by
  have le := m.body.le_ceiling
  rw [show m.body.items.flatMap Codec.encode = m.body.items from List.flatMap_singleton' _] at le
  simp only [Wire.bytes,Wire.frame,List.length_append,List.length_cons,List.length_nil]
  omega

public theorem offset_bound (v : Supported d plan q a z) : offset v < 2^26 := by
  have front := frame_bound (stream v).extensions.toHandshake
  have cert := frame_bound (stream v).certificate.toHandshake
  unfold offset preceding
  cases (stream v).request with
  | none =>
    simp only [Option.toList_none,List.flatMap_nil,List.length_append,List.length_nil]
    omega
  | some req =>
    have size := frame_bound req.toHandshake
    simp only [Option.toList_some,List.flatMap_cons,List.flatMap_nil,List.length_append,
      List.length_nil]
    omega

public theorem within (env : Conditional.Environment d plan en q)
    (v : Supported d plan q a z) {j : Nat} (lt : j < 8 + (needed a.val.length v).right.length) :
    offset v + j < (raw v).length := by
  obtain ⟨alg,pre,post,_,len,eq⟩ := supported_at env v
  have head : (header alg (needed a.val.length v).right.length).length = 8 := rfl
  rw [eq,List.length_append,List.length_append,List.length_append,head]
  omega

/-- Values of the actual stream, at absolute positions. No equality is
required for bytes beyond the end of the sample's plaintext. -/
@[expose] public def Material (row : A → Supported d plan q a z) (src : A → Bits) : Prop :=
  ∀ j, ∀ b : Fin 8, ∃ i, ∀ u, j < (raw (row u)).length →
    wire (src u) i = ((raw (row u))[j]?.getD 0).toNat.testBit b.val

/-- Address pins are chosen once across all rows. They can encode the
offset directly, or merely distinguish the possible offsets. -/
@[expose] public def Address (row : A → Supported d plan q a z)
    (src : A → Bits) (k : Nat) : Prop :=
  ∃ pins : List Nat, pins.length ≤ k ∧
    ∀ u v, (∀ i ∈ pins, wire (src u) i = wire (src v) i) → offset (row u) = offset (row v)

public theorem address_word (available : Available src 26 (offset ∘ row)) :
    Address row src 26 := by
  let pick := fun j : Fin 26 => (available j).choose
  refine ⟨List.ofFn pick,by simp only [List.length_ofFn,Nat.le_refl],?_⟩
  intro u v same
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases small : j < 26
  · let k : Fin 26 := ⟨j,small⟩
    exact ((available k).choose_spec u).symm.trans
      ((same (pick k) (List.mem_ofFn.mpr ⟨k,rfl⟩)).trans ((available k).choose_spec v))
  have le := Nat.pow_le_pow_right (by decide : 2 > 0) (Nat.le_of_not_lt small)
  rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (offset_bound _) le),
    Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (offset_bound _) le)]

public theorem address_fixed (same : ∀ u v, offset (row u) = offset (row v)) :
    Address row src 0 := ⟨[],Nat.le_refl _,fun u v _ => same u v⟩

/-- After resolving the address, branch to the fixed data positions for
that address. This only counts decisions along one path. -/
public theorem Address.read {k r : Nat} (addr : Address row src k)
    (bound : k+r ≤ depth) {want : A → Bool} {care : A → Prop}
    (finish : ∀ (n : Nat), r ≤ n → ∀ (P : A → Prop), (∀ u, P u → care u) →
      ∀ pos, (∀ u, P u → offset (row u) = pos) → BitsTest.Reads src want n P) :
    BitsTest.Reads src want depth care := by
  obtain ⟨pins,len,det⟩ := addr
  have room : pins.length + r ≤ depth := by omega
  clear len bound
  suffices ∀ P : A → Prop, (∀ u, P u → care u) →
      (∀ u v, P u → P v → (∀ i ∈ pins, wire (src u) i = wire (src v) i) →
        offset (row u) = offset (row v)) → BitsTest.Reads src want depth P from
    this care (fun _ h => h) (fun u v _ _ => det u v)
  clear det
  induction pins generalizing depth with
  | nil =>
    intro P incl same
    by_cases yes : ∃ u, P u
    · obtain ⟨v,hv⟩ := yes
      exact finish depth (by simp only [List.length_nil,Nat.zero_add] at room; exact room)
        P incl (offset (row v)) (fun u hu => same u v hu hv (fun _ h => by cases h))
    exact fixed_bit (fun u _ hu _ => (yes ⟨u,hu⟩).elim)
  | cons i rest ih =>
    rw [List.length_cons] at room
    cases depth with
    | zero => omega
    | succ depth =>
      intro P incl same
      refine ⟨i,fun b => ih (by omega) _ (fun u h => incl u h.1) ?_⟩
      intro u v hu hv agree
      apply same u v hu.1 hv.1
      intro j hj
      rcases List.mem_cons.mp hj with rfl | mem
      · exact hu.2.trans hv.2.symm
      exact agree j mem

end TlsAuthentication.Foundations.Signatures.Order.SignPacket
