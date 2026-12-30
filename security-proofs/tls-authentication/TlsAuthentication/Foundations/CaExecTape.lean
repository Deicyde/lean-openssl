module

public import TlsAuthentication.Foundations.DriverCanonicalLog
import all TlsAuthentication.Foundations.Randomness

/-! # The two fixed-width parts of each authority simulation slot

The fixed advice is cut at the original service boundaries. The
random input to signing is the exact block assigned to this slot.
-/

namespace TlsAuthentication.Foundations.Authority.Machine
open Targets Composition Experiment Circuit Spec.TlsConn Signatures.Order
open Targets.Recorder (actual instrument)
variable {Ω S A : Type} {d : Deployment Ω S} {plan : ServicePlan S} {en : Enrollment Ω}
  {g : Game Ω S A} {p : PublicInput} {s : S} {tape : Bytes} {width : Nat}
  {q : Resources} {ω : Ω} {a : d.Attacker} {z : Advice d} {x : Observation}

@[expose] public def parts (tape : Bytes) (width id : Nat) : Bytes × Bytes :=
  let chunk := (tape.drop (id * (96 + width))).take (96 + width)
  (chunk.take 96,chunk.drop 96)

private theorem segment {f : Nat → Bytes} {xs : List Nat} {j i : Nat}
    (all : ∀ k ∈ xs, (f k).length = width) (atPos : xs[j]? = some i) :
    ((xs.flatMap f).drop (j * width)).take width = f i := by
  induction xs generalizing j with
  | nil => simp at atPos
  | cons k ks ih =>
    have length := all k List.mem_cons_self
    cases j with
    | zero =>
      cases atPos
      rw [List.flatMap_cons,Nat.zero_mul,List.drop_zero,List.take_left' length]
    | succ j =>
      rw [List.flatMap_cons,Nat.succ_mul,Nat.add_comm,← List.drop_drop,List.drop_left' length]
      rw [List.getElem?_cons_succ] at atPos
      exact ih (fun x hx => all x (List.mem_cons_of_mem _ hx)) atPos

public theorem parts_eq (coins : IndependentCoins d plan en) (hw : d.law.support ω)
    {id : Nat} (hi : id < plan.slots) :
    parts (serviceTape d plan ω) en.signWidth id =
      (d.server.ephemeral (d.initial ω) id,plan.signCoins (d.initial ω) id) := by
  let blocks := fun k => d.server.ephemeral (d.initial ω) k ++ plan.signCoins (d.initial ω) k
  have len (k) (mem : k ∈ List.range plan.slots) : (blocks k).length = 96 + en.signWidth := by
    obtain ⟨l,r⟩ := coins.lengths ω hw k (List.mem_range.mp mem)
    unfold blocks
    rw [List.length_append,l,r]
  have exactBlock := segment len (j := id) (i := id) (by simp [hi])
  have ep := (coins.lengths ω hw id hi).1
  unfold blocks at exactBlock
  simp only [parts,serviceTape,exactBlock,List.take_left' ep,List.drop_left' ep]

end TlsAuthentication.Foundations.Authority.Machine
