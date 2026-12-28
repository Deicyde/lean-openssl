module

public import TlsAuthentication.Foundations.PartitionGap
public import TlsAuthentication.Foundations.Channel
public import TlsAuthentication.Foundations.Signatures
public import TlsAuthentication.Foundations.OriginsSession

/-!
# Independent choice of an eligible player on a joint experiment

Every player is costed. Its complete description is independent of the
whole primitive tape. The test may adapt to oracle replies within the game.
-/

namespace TlsAuthentication.Foundations.Oracle
open Targets Composition

public structure Challenge {Ω : Type} (d : Law Ω) (l : Limits) (n : Nat) where
  tape : Ω → Bytes
  player : Ω → {p : Player // Eligible l p}
  uniform : Uniform d tape n
  independent : ∀ a b, d.probability (fun ω => player ω = a ∧ tape ω = b) =
    d.probability (fun ω => player ω = a) * d.probability (fun ω => tape ω = b)

namespace Challenge
variable {Ω : Type} {d : Law Ω} {l : Limits} {n : Nat} (c : Challenge d l n)

@[expose] public def event (test : Player → Bytes → Prop) (ω : Ω) : Prop :=
  test (c.player ω).val (c.tape ω)

public theorem bound (test : Player → Bytes → Prop) {ε : Rat}
    (h : ∀ p, Eligible l p → d.probability (fun ω => test p (c.tape ω)) ≤ ε) :
    d.probability (c.event test) ≤ ε := by
  refine d.selection_bound_of_joint c.player c.tape _ (fun p ω => test p.val (c.tape ω)) ε
    (fun _ _ hit => hit) (fun p => h _ p.property) c.independent ?_
  intro _ _ _ _ _ same
  rw [same]

public theorem gap (real ideal : Player → Bytes → Prop) {ε : Rat}
    (h : ∀ p, Eligible l p → Gap (d.probability (fun ω => real p (c.tape ω)))
      (d.probability (fun ω => ideal p (c.tape ω))) ε) :
    Gap (d.probability (c.event real)) (d.probability (c.event ideal)) ε :=
  d.test_gap c.player c.tape (fun p => real p.val) (fun p => ideal p.val) ε
    (fun p => h _ p.property) c.independent

end Challenge
end TlsAuthentication.Foundations.Oracle
