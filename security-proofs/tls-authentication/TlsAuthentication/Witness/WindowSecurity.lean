module

public import TlsAuthentication.Witness.NonceSecurity
public import TlsAuthentication.Foundations.DrawWindowGame
import all TlsAuthentication.Targets.Client
import all TlsAuthentication.Targets.Game
import all Spec
import all tls.Connection.State

/-!
# A single interval bound over every network program at the example site

Both the program and the recorder are existentially quantified inside
the event. The player is fixed by the target list and the position.
The proof uses neither a security conclusion nor a deployment witness.
-/

namespace TlsAuthentication.Witness.Site.Example
open Targets Foundations Composition Experiment Spec.TlsConn Calibration Generator.Window

attribute [local irreducible] law key credential secret Generator.FirstRequest

variable {derive : Issuance.Derive}
local notation "I" => issuer derive
local notation "R" => Direct.responder front
local notation "D" => deployment I R
local notation "sitePlan" => plan I R

@[expose] public def SeenWindow (derive : Issuance.Derive) (start n : Nat) (xs : List Bytes)
    (ω : Tape) : Prop :=
  let d := deployment (issuer derive) R
  ∃ (a : d.Attacker) (r : Recorder), ∃ v last t b w,
    Captured r d.address (d.game.sample a ω) v last t b w ∧ part start n (Origins.firstRandom b) ∈ xs

public theorem seen_window_bound
    (apart : ∀ s, Spec.Ed25519.publicKey s ≠ Spec.Ed25519.publicKey (derive s))
    (gen : GeneratorSecurity D sitePlan (enrollment I) resources.generator errors.generator)
    (start n : Nat) (inside : start+n ≤ 32) (xs : List Bytes)
    (lengths : ∀ bs ∈ xs, bs.length = n) (cost : charge 15885 n xs.length ≤ resources.work) :
    law.probability (SeenWindow derive start n xs) ≤ (xs.length : Rat) / 256^n + 1 / 2^64 := by
  have request : ∀ u, law.support u → SeenWindow derive start n xs u →
      ∃ bs, Generator.FirstRequest D u bs 1 ∧ part start n bs ∈ xs := by
    rintro ω _ ⟨a,r,v,last,t,b,w,cap,mem⟩
    exact ⟨_,any_first_request (Direct.plain (ca apart)) cap,mem⟩
  have bounded := Generator.Window.probability (q := resources) (d := D) (plan := sitePlan)
    (en := enrollment I) (ε := errors.generator) (P := SeenWindow derive start n xs)
    (by decide) gen (width := 15885) (fun _ hw => aux_width apart hw) inside lengths cost request
  exact bounded

public theorem seen_thirteen
    (apart : ∀ s, Spec.Ed25519.publicKey s ≠ Spec.Ed25519.publicKey (derive s))
    (gen : GeneratorSecurity D sitePlan (enrollment I) resources.generator errors.generator)
    (start : Nat) (inside : start+13 ≤ 32) (xs : List Bytes)
    (size : xs.length ≤ 2^40) (lengths : ∀ bs ∈ xs, bs.length = 13) :
    law.probability (SeenWindow derive start 13 xs) ≤ 1 / 2^63 := by
  have price := Nat.le_trans (monotone (n := 13) (by decide +kernel :
    15885 ≤ 10*resources.endpoint + 3) size) price13.1
  refine Rat.le_trans (seen_window_bound apart gen start 13 inside xs lengths price) ?_
  have le := Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr size)
    (by decide +kernel : 0 ≤ ((256:Rat)^13)⁻¹)
  rw [Rat.div_def (xs.length : Rat)]
  exact Rat.le_trans (Rat.add_le_add_right.mpr le) (by decide +kernel)

end TlsAuthentication.Witness.Site.Example
