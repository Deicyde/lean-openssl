module

public import TlsAuthentication.Foundations.SignBitsFinite
public import TlsAuthentication.Foundations.SignBitsShort
public import TlsAuthentication.Foundations.SignHandleLength
public import TlsAuthentication.Foundations.SignBranches

/-! # Consequences for the original two fresh-message branches

A failure forces conflicts in a smallest family above the primitive
allowance. For the sufficient condition, a family member is a real
supported execution, with the right advice and the right flag. The
prover may select the family, never the individual sample inside it.
-/

namespace TlsAuthentication.Foundations.Signatures.Order.BitsTest
open Targets Circuit Authority.Lookup

open Online (Supported live needed)
variable {Ω S : Type} {d : Deployment Ω S} {plan : ServicePlan S} {en : Enrollment Ω}
  {q : Resources} {a : d.Attacker} {z : Advice d} {depth base width : Nat}

open Composition Experiment Targets.Recorder
variable {A : Type} {row : A → Supported d plan q a z} {ε : Rat} {flag : Bool}

variable {xs : List (Branch d plan q a z flag)}


open Spec.TlsConn (VerifiedImplementation)
variable {r : Recorder} {e : Advantages} {v : VerifiedImplementation d.address}

public theorem accepted_bound (env : Conditional.Environment d plan en q) :
    LengthBound d plan q 2048 :=
  ⟨by decide,fun _ _ => Online.terminal_signature_length env⟩

/-- Every minimal family in the indicated branch has such a conflict,
even after choosing the preliminary circuits for that particular family. -/
public theorem Minimal.conflict (env : Conditional.Environment d plan en q)
    (game : SignatureSecurity d.game plan.signCoins plan.slots (q.limits d.limits.rounds) ε)
    (h : Minimal en ε xs) :
    Obstruction (liftRow ∘ xs.get) 4 11000 2048 :=
  obstruction env game (paid_short env.cost) (accepted_bound env) h.1

public theorem calibrated_conflict
    (env : Conditional.Environment d plan en Calibration.resources)
    (network : d.limits = Calibration.network)
    (game : SignatureSecurity d.game plan.signCoins plan.slots
      (Calibration.resources.limits d.limits.rounds) ε)
    {xs : List (Branch d plan Calibration.resources a z flag)} (h : Minimal en ε xs) :
    Obstruction (liftRow ∘ xs.get) 29 (2^39) 2048 :=
  obstruction env game (by rw [network]; exact calibrated_short) (accepted_bound env) h.1

public theorem signature_or_conflict (env : Conditional.Environment d plan en q)
    (game : SignatureSecurity d.game plan.signCoins plan.slots
      (q.limits d.limits.rounds) e.signature)
    (hr : Recording d r) (v : VerifiedImplementation d.address) :
    d.game.SignatureBound r (budget d v plan q e) ∨
    ∃ (a : d.Attacker) (z : Advice d) (xs : List (Branch d plan q a z false)),
      Credit.CellExcess d plan en q e.signature a z false ∧
      Minimal en e.signature xs ∧ Obstruction (liftRow ∘ xs.get) 4 11000 2048 := by
  by_cases ok : ∀ a, d.law.probability (Credit.Need d q a false) ≤ e.signature
  · exact .inl (Credit.signature env v hr ok)
  obtain ⟨a,bad⟩ := Classical.not_forall.mp ok
  obtain ⟨z,cell⟩ := Credit.cell_of_excess env game (Rat.not_le.mp bad)
  obtain ⟨xs,h⟩ := representative cell
  exact .inr ⟨a,z,xs,cell,h,h.conflict env game⟩

/-- One representative per occurring seed and signing tape suffices.
Neither the desired probability nor a claim of successful replay
occurs in this local condition. -/
@[expose] public def LocalBranch (d : Deployment Ω S) (plan : ServicePlan S)
    (en : Enrollment Ω) (q : Resources) (flag : Bool) : Prop :=
  ∀ (a : d.Attacker) (z : Advice d),
    ∃ (xs : List (Branch d plan q a z flag)) (depth base : Nat),
      (∀ u : Branch d plan q a z flag, ∃ i,
        en.seed (xs.get i).val = en.seed u.val ∧
        signingTapes d plan (xs.get i).val = signingTapes d plan u.val) ∧
      Paid d.limits q depth base 2048 ∧ LocalFields (liftRow ∘ xs.get) depth base 2048

public theorem branch_bound (env : Conditional.Environment d plan en q)
    (game : SignatureSecurity d.game plan.signCoins plan.slots (q.limits d.limits.rounds) ε)
    (fields : LocalBranch d plan en q flag) (a : d.Attacker) :
    d.law.probability (Credit.Need d q a flag) ≤ ε := by
  apply Credit.cell_average env.coins
  intro z
  obtain ⟨xs,depth,base,all,cost,bits⟩ := fields a z
  have h := d.law.probability_le_add (P := Credit.CellDemand d plan en q a z flag)
    (Q := Projects en (liftRow ∘ xs.get)) (Bad := fun _ => False) (by
      rintro ω _ _ ⟨v,hv,same,need,seed,tapes⟩
      obtain ⟨i,si,ti⟩ := all ⟨v,hv,same,need⟩
      exact ⟨i,si.trans seed,ti.trans tapes⟩)
  rw [d.law.probability_false,Rat.add_zero] at h
  exact Rat.le_trans h (bits.bound env game cost (accepted_bound env))

public theorem signature (env : Conditional.Environment d plan en q)
    (game : SignatureSecurity d.game plan.signCoins plan.slots
      (q.limits d.limits.rounds) e.signature)
    (hr : Recording d r)
    (fields : LocalBranch d plan en q false) :
    d.game.SignatureBound r (budget d v plan q e) :=
  Credit.signature env v hr (branch_bound env game fields)

public theorem transcript (env : Conditional.Environment d plan en q)
    (game : SignatureSecurity d.game plan.signCoins plan.slots
      (q.limits d.limits.rounds) e.signature)
    (hr : Recording d r) (pki : d.game.AuthorizationBound r (budget d v plan q e))
    (fields : LocalBranch d plan en q true)
    (older : Origins.OmissionEstimate d (instrument actual) q e) :
    d.game.TranscriptBound r (budget d v plan q e) :=
  Credit.transcript env pki hr (branch_bound env game fields) older

end TlsAuthentication.Foundations.Signatures.Order.BitsTest
