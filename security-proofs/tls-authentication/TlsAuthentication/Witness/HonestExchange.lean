module

public import X25519LadderTheorems
import all Curve25519
import all Curve25519Theorems
import all Curve25519EdwardsTheorems
import all X25519
import all X25519LadderTheorems
import all Ed25519Theorems
import all PrimeField
import all Endian

namespace TlsAuthentication.Witness.Site.Exchange
open Lean.Grind Spec.Curve25519 Spec.PrimeField Spec.X25519
open Spec.EcGroup.Edwards Spec.EcGroup.Mont

/-!
# Successful X25519 exchange for any two honestly generated shares

The published subgroup order is checked once. Clamping produces a nonzero
scalar modulo that order. A zero encoded Montgomery coordinate would force
the doubled Edwards point to be neutral, contradicting the order of the base.
-/
set_option maxRecDepth 4096 in
private theorem subgroup_prime : IsPrime order := by
  have step1 := IsPrime.of_trial 2551 (by decide +kernel)
  have step2 := IsPrime.of_pocklington_powMod 1224481
    [(2551, 2)]
    (by simp [step1]) (by decide +kernel)
  have step3 := IsPrime.of_trial 531581 (by decide +kernel)
  have step4 := IsPrime.of_pocklington_powMod 1257559732178653
    [(1224481, 2), (531581, 2)]
    (by simp [step2, step3]) (by decide +kernel)
  have step5 := IsPrime.of_pocklington_powMod 4434155615661930479
    [(1257559732178653, 2)]
    (by simp [step4]) (by decide +kernel)
  have step6 := IsPrime.of_pocklington_powMod
    172054593956031949258510691
    [(4434155615661930479, 2)]
    (by simp [step5]) (by decide +kernel)
  have step7 := IsPrime.of_pocklington_powMod
    19757330305831588566944191468367130476339
    [(172054593956031949258510691, 2)]
    (by simp [step6]) (by decide +kernel)
  have step8 := IsPrime.of_pocklington_powMod
    276602624281642239937218680557139826668747
    [(19757330305831588566944191468367130476339, 2)]
    (by simp [step7]) (by decide +kernel)
  have step9 := IsPrime.of_pocklington_powMod
    order
    [(276602624281642239937218680557139826668747, 2)]
    (by simp [step8]) (by decide +kernel)
  exact step9

private theorem clamped (a : Vector UInt8 32) : ¬ order ∣ decodeScalar25519 a := by
  obtain ⟨m, hm, eq⟩ := decodeScalar25519_eq a
  rw [eq, show 2^254 + 8*m = 8 * (2^251 + m) by omega]
  intro h
  rcases subgroup_prime.dvd_mul h with h | h
  · exact (by decide +kernel : ¬ order ∣ 8) h
  · have larg : 2^252 < order := by decide +kernel
    have le := Nat.le_of_dvd (by omega : 0 < 2^251 + m) h
    omega

private theorem smul_gcd (p : Point GF25519) (m n : Nat) :
    smul m p = zero → smul n p = zero → smul (Nat.gcd m n) p = zero := by
  induction m, n using Nat.gcd.induction with
  | H0 n => rw [Nat.gcd_zero_left]; exact fun _ h => h
  | H1 m n _ ih =>
    intro hm hn
    rw [Nat.gcd_rec]
    exact ih ((smul_mod_of_smul_eq_zero hm n).symm.trans hn) hm

private theorem twice_zero (P : Point GF25519) (h : uOf P = 0) :
    smul 2 P = zero := by
  have sq : P.y * P.y = 1 := by
    by_cases hy : 1 - P.y = 0
    · grind
    have eq := congrArg (fun x => x * (1 - P.y)) h
    rw [uOf, Field.div_eq_mul_inv, Semiring.mul_assoc, Field.inv_mul_cancel hy,
      Semiring.mul_one, Semiring.zero_mul] at eq
    grind
  have hx := x_eq_zero_of_y_sq P sq
  have self : neg P = P := by
    refine Point.ext' ?_ rfl
    change -P.x = P.x
    rw [hx]; grind
  rw [smul_succ, smul_one]
  simpa only [self] using add_neg P

private theorem coord_ne (a b : Vector UInt8 32) :
    uOf (smul (decodeScalar25519 a * decodeScalar25519 b) basePoint) ≠ 0 := by
  intro h
  have dbl := twice_zero _ h
  rw [← smul_mul] at dbl
  have prime := subgroup_prime
  have cop : Nat.Coprime order (2 * (decodeScalar25519 a * decodeScalar25519 b)) := by
    apply prime.coprime_of_not_dvd
    intro divides
    rcases prime.dvd_mul divides with two | ab
    · exact (by decide +kernel : ¬ order ∣ 2) two
    · exact (prime.dvd_mul ab).elim (clamped a) (clamped b)
  have one := smul_gcd _ _ _ Spec.Ed25519.order_smul_basePoint dbl
  rw [cop.gcd_eq_one, smul_one] at one
  have diff : basePoint.y ≠ (zero : Point GF25519).y := by decide +kernel
  exact diff (congrArg Point.y one)

/-- The X25519 rejection test never rejects an exchange between two
honestly generated shares. Both inputs range over all 32-byte vectors. -/
public theorem nonzero (a b : Vector UInt8 32) :
    isAllZero (sharedSecret b (publicKey a)) = false := by
  have hb : basePointU = encodeUCoordinate (toMontgomery (toSpec basePoint)).1 := by
    rw [toSpec_basePoint,toMontgomery_basePoint]; rfl
  rw [sharedSecret, publicKey, hb, X25519_toMontgomery a _ (onCurve_toSpec _),
    repeat_add_toSpec, X25519_toMontgomery b _ (onCurve_toSpec _), repeat_add_toSpec,
    ← smul_mul, isAllZero]
  apply Bool.eq_false_iff.mpr
  intro h
  have eq := congrArg decodeUCoordinate (eq_of_beq h)
  rw [decodeUCoordinate_encodeUCoordinate,
    show decodeUCoordinate (Vector.replicate 32 0) = 0 by decide +kernel] at eq
  have converted := congrArg FieldElement.toGF eq
  rw [toMontgomery_fst _ (onCurve_toSpec _), ofSpec_toSpec] at converted
  exact coord_ne b a converted

end TlsAuthentication.Witness.Site.Exchange
