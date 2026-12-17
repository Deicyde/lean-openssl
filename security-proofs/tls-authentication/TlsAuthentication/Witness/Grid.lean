module

public import TlsAuthentication.Witness.Uniform
import all HostComp

/-!
# Independent host randomness for the bounded TLS client

The setup and 64 later calls each have 256 byte positions. We identify a
complete assignment of this grid with a unique row-major tape on the support
of the joint law. The clock may depend on the original sample.
-/
namespace TlsAuthentication.Witness
open Composition Targets Foundations

/-- Clock in nanoseconds and random bytes indexed by part and call. The
independence claim below covers exactly the bounded grid. -/
@[expose] public def gridHost (epoch : Nat) (bs : Bytes) : Spec.Host :=
  fun i op j => match op with
  | .clock => epoch * 10^9
  | .randomByte => bs[i * 256 + j]?.getD 0

public theorem grid_clock (epoch : Nat) (bs : Bytes) (i j : Nat) :
    gridHost epoch bs i .clock j / 10^9 = epoch := by
  exact Nat.mul_div_cancel epoch (n := 10^9) (by decide)

/-- Serialize an assignment in the same order as the host lookup. -/
@[expose] public def packGrid (tape : Fin 65 → Fin 256 → UInt8) : Bytes :=
  List.ofFn fun k : Fin (65 * 256) =>
    tape ⟨k.val / 256, by omega⟩ ⟨k.val % 256, Nat.mod_lt _ (by decide)⟩

public theorem packGrid_length (tape : Fin 65 → Fin 256 → UInt8) :
    (packGrid tape).length = 65 * 256 := List.length_ofFn

private theorem pack_get (tape : Fin 65 → Fin 256 → UInt8) (k : Nat)
    (h : k < (packGrid tape).length) :
    (packGrid tape)[k] = tape ⟨k / 256, by rw [packGrid_length] at h; omega⟩
      ⟨k % 256, Nat.mod_lt _ (by decide)⟩ := by
  exact List.getElem_ofFn h

public theorem grid_iff (epoch : Nat) (bs : Bytes) (len : bs.length = 65 * 256)
    (tape : Fin 65 → Fin 256 → UInt8) :
    (∀ (i : Fin 65) (j : Fin 256), gridHost epoch bs i.val .randomByte j.val = tape i j) ↔
    bs = packGrid tape := by
  constructor
  · intro heq
    apply List.ext_getElem
    · rw [len, packGrid_length]
    intro k h₁ h₂
    let i : Fin 65 := ⟨k / 256, by omega⟩
    let j : Fin 256 := ⟨k % 256, by omega⟩
    have eq : i.val * 256 + j.val = k := by dsimp [i, j]; omega
    have m := heq i j
    change (bs[i.val * 256 + j.val]?).getD 0 = _ at m
    rw [eq, List.getElem?_eq_getElem h₁] at m
    rw [pack_get tape k h₂]
    exact m
  · intro eq i j
    rw [eq]
    have h : i.val * 256 + j.val < (packGrid tape).length := by
      rw [packGrid_length]
      omega
    change ((packGrid tape)[i.val * 256 + j.val]?).getD 0 = _
    rw [List.getElem?_eq_getElem h, Option.getD_some, pack_get tape _ h]
    congr 1 <;> apply Fin.ext <;> dsimp <;> omega

/-- Every grid assignment factors independently of any original event. -/
public theorem grid_law {Ω : Type} (d : Law Ω) (epoch : Ω → Nat)
    (tape : Fin 65 → Fin 256 → UInt8) (E : Ω → Prop) :
    (extend d (65 * 256)).probability (fun ω => E ω.1 ∧
      ∀ (i : Fin 65) (j : Fin 256), gridHost (epoch ω.1) ω.2 i.val .randomByte j.val = tape i j) *
      (256 : Rat)^(65 * 256) = (extend d (65 * 256)).probability (fun ω => E ω.1) := by
  have eq := (extend d (65 * 256)).probability_congr
    (P := fun ω => E ω.1 ∧ ∀ (i : Fin 65) (j : Fin 256),
      gridHost (epoch ω.1) ω.2 i.val .randomByte j.val = tape i j)
    (Q := fun ω => E ω.1 ∧ ω.2 = packGrid tape)
    (fun ω hw => and_congr_right fun _ =>
      grid_iff _ ω.2 ((extend_support _ _ ω).mp hw).2 tape)
  have p := product d (65 * 256)
  rw [eq, p.2.1 E]
  exact p.2.2 E (packGrid tape) (packGrid_length tape)

end TlsAuthentication.Witness
