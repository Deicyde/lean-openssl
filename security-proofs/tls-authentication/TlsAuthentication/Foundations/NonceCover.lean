module

public import TlsAuthentication.Foundations.NonceTape
public import TlsAuthentication.Calibration
import TlsAuthentication.Witness.Dispersion

/-!
# Charging ideal transcript tests after fixing all randomness except the nonce

Each of the two hash charges can pay for a player or for a finite set
of exceptional nonces. The exception list is used only in the counting
argument and never supplied to the player.
-/

namespace TlsAuthentication.Foundations.Generator
open Targets Composition

variable {Ω : Type} {l : Limits} {ε : Rat}

@[expose] public def PaidSlice (l : Limits) (ε : Rat) (A : Bytes → Prop) : Prop :=
  (∃ xs : List Bytes, (xs.length : Rat) ≤ ε * 256^32 ∧
    ∀ nonce : Bytes, nonce.length = 32 → A nonce → nonce ∈ xs) ∨
  (∃ p, Oracle.Eligible l p ∧
    ∀ nonce : Bytes, nonce.length = 32 → A nonce → TranscriptHash.Win nonce p)

@[expose] public def TwoSlices (l : Limits) (ε : Rat) (P : Bytes → Prop) : Prop :=
  ∃ A B : Bytes → Prop, PaidSlice l ε A ∧ PaidSlice l ε B ∧
    ∀ nonce : Bytes, nonce.length = 32 → P nonce → A nonce ∨ B nonce

public theorem TwoSlices.one {P : Bytes → Prop} (paid : PaidSlice l ε P) :
    TwoSlices l ε P :=
  ⟨P,P,paid,paid,fun _ _ h => .inl h⟩

public theorem calibrated_slice {P : Bytes → Prop} {xs : List Bytes}
    (small : xs.length ≤ 2^192)
    (cover : ∀ nonce : Bytes, nonce.length = 32 → P nonce → nonce ∈ xs) :
    PaidSlice l Calibration.errors.hash P := by
  exact .inl ⟨xs,Rat.le_trans (Rat.natCast_le_natCast.mpr small)
    (by decide +kernel : ((2^192 : Nat) : Rat) ≤ Calibration.errors.hash * 256^32),cover⟩

public theorem PaidSlice.bound {law : Law Ω} {f : Ω → Bytes} {A : Bytes → Prop}
    (paid : PaidSlice l ε A) (hash : TranscriptHashSecurity l ε)
    (uniform : Oracle.Uniform law f 32) : law.probability (fun x => A (f x)) ≤ ε := by
  rcases paid with ⟨xs,size,covers⟩ | ⟨p,fits,win⟩
  · apply Rat.le_of_mul_le_mul_right _ (Rat.pow_pos (n := 32) (by decide : (0 : Rat) < 256))
    exact Rat.le_trans (Witness.uniform_cover uniform A xs covers) size
  · refine Rat.le_trans ?_ (hash _ law f uniform p fits)
    have sub := law.probability_le_add (P := fun x => A (f x))
      (Q := fun x => TranscriptHash.Win (f x) p) (Bad := fun _ => False)
      (fun x hx _ h => win (f x) (uniform.1 x hx) h)
    rwa [law.probability_false,Rat.add_zero] at sub

public theorem TwoSlices.bound {law : Law Ω} {f : Ω → Bytes} {P : Bytes → Prop}
    (paid : TwoSlices l ε P) (hash : TranscriptHashSecurity l ε)
    (uniform : Oracle.Uniform law f 32) :
    law.probability (fun x => P (f x)) ≤ 2 * ε := by
  obtain ⟨A,B,one,two,cover⟩ := paid
  rw [show (2 : Rat) = 1 + 1 by decide +kernel,Rat.add_mul,Rat.one_mul]
  refine Rat.le_trans (law.probability_le_add (Q := fun x => A (f x))
    (Bad := fun x => B (f x)) ?_) (Rat.le_trans (Rat.add_le_add_right.mpr
      (one.bound hash uniform)) (Rat.add_le_add_left.mpr (two.bound hash uniform)))
  exact fun x hx no h => (cover _ (uniform.1 x hx) h).resolve_right no

/-- Selection depends on the base sample and the entire suffix. It may
use different kinds of evidence at different indices. -/
public theorem slice_bound (base : Law Ω) (n : Nat) (hash : TranscriptHashSecurity l ε)
    (P : Ω → Bytes → Bytes → Prop)
    (paid : ∀ ω, base.support ω → ∀ s : Bytes, s.length = n → TwoSlices l ε (P ω s)) :
    (trialLaw base n).probability (fun x => P x.1 x.2.2 x.2.1) ≤ 2 * ε := by
  let Q := fun z : Ω × Bytes => fun x : Trial Ω =>
    base.support z.1 ∧ z.2.length = n ∧ P z.1 z.2 x.2.1
  refine Law.selection_bound_of_joint _ (fun x => (x.1,x.2.2)) (fun x => x.2.1)
    _ Q _ ?_ ?_ (nonce_joint base n) ?_
  · intro x hx h
    obtain ⟨hw,_,hs⟩ := (trial_support _ _ _).mp hx
    exact ⟨hw,hs,h⟩
  · rintro ⟨ω,s⟩
    have yes : TwoSlices l ε (fun b => base.support ω ∧ s.length = n ∧ P ω s b) := by
      by_cases ok : base.support ω ∧ s.length = n
      · obtain ⟨A,B,ha,hb,h⟩ := paid ω ok.1 s ok.2
        exact ⟨A,B,ha,hb,fun b len hit => h b len hit.2.2⟩
      · obtain ⟨u,hu⟩ := base.exists_support
        obtain ⟨A,B,ha,hb,_⟩ := paid u hu (List.replicate n 0) (List.length_replicate ..)
        exact ⟨A,B,ha,hb,fun _ _ hit => (ok ⟨hit.1,hit.2.1⟩).elim⟩
    exact yes.bound hash (nonce_uniform base n)
  · intro z u v _ _ eq
    unfold Q
    rw [eq]

end TlsAuthentication.Foundations.Generator
