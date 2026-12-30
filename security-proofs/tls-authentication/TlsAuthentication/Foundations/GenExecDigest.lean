module

public import TlsAuthentication.Foundations.GenExecPartition
public import TlsAuthentication.Foundations.GenExecHash
public import TlsAuthentication.Foundations.GenExecPins
import all TlsAuthentication.Foundations.SessionUnion
import all TlsAuthentication.Foundations.TranscriptObserved

/-! # Paying for two transcript replays with the original hash allowance

The cells are fixed before the hash challenge. One result covers
signed omissions and the other covers all digest discrepancies in a
session, including those at the cut before Finished.
-/

namespace TlsAuthentication.Foundations.Generator.Machine
open Targets Composition Experiment Circuit Spec.TlsConn Spec.TlsClient Recorder.Progress
open Origins.ShareCases (replay)

variable {Ω S : Type} {d : Deployment Ω S} {plan : ServicePlan S} {en : Enrollment Ω}
  {q : Resources} {u v : Ω} {xs : List Reply} {n : Nat} {bs : Bytes} {a : d.Attacker}
open Origins.SessionProduct (Split)
open Origins.TranscriptReplay (work select Fields Represents)
open Dictionary (nonce)

variable {P : Ω → Prop} {ε : Rat} {e : Advantages} {depth base : Nat}

variable {Ξ Z : Type} {advice : Ξ → Z} {challenge : Ξ → Bytes} {law : Law Ξ}

public theorem linked_bound (env : Conditional.Environment d plan en q)
    (hash : TranscriptHashSecurity (q.limits 1) ε)
    (split : Split law advice challenge 32)
    (index : Z → Ω × Bytes)
    (good : ∀ x, law.support x → d.law.support (index (advice x)).1 ∧
      (index (advice x)).2.length = q.draws - 32)
    (fields : Bytes → Fields → Prop) (valid : ∀ bs f, fields bs f → Represents bs f)
    (full : ∀ u, d.law.support u → P u → ∃ f, fields (nonce d a u) f)
    (fits : Fits d plan en q a P fields) :
    law.probability (fun x =>
      let z := index (advice x)
      Linked d plan en q a P z.1 (challenge x ++ z.2)) ≤ 2 * ε := by
  obtain ⟨f,workOK⟩ := fits
  let cell := fun i z => sectionOf d plan en q a P f i (index z)
  refine Rat.le_trans (Origins.event_le _ ?_) (hash_covered env hash split fields valid
    cell (nonce d a) (fun _ _ u hu h => full u hu h.1.1) ?_)
  · intro x hx hit
    obtain ⟨u,hu,h,eq⟩ :=
      (slice_exact env (good x hx).1 (split.uniform.1 x hx) (index (advice x)).2).mp hit
    exact ⟨_,u,hu,⟨h,rfl⟩,eq⟩
  rintro x hx i u hu ⟨h,rfl⟩ _
  exact workOK _ (good x hx).1 (good x hx).2 u hu h

open Origins (SignedOmission)
open Origins.TranscriptReplay (joint ObservedFields)
open Dictionary (Hit)

public theorem omission (env : Conditional.Environment d plan en q)
    (gen : GeneratorSecurity d plan en q.generator e.generator)
    (hash : TranscriptHashSecurity (q.limits 1) e.hash)
    (paid : Affordable q depth base)
    (easy : ¬ Hard d plan en q a (Hit d q a SignedOmission) depth base)
    (fits : Fits d plan en q a (Hit d q a SignedOmission) (ObservedFields d q a)) :
    d.law.probability (Hit d q a SignedOmission) ≤ e.generator + 2 * e.hash := by
  have real := compare env gen (Origins.TranscriptReplay.product env)
    (fun _ _ h => offered_hit h) paid easy
  have split : Split (joint d q) (fun x => (x.1,x.2.2)) (fun x => x.2.1) 32 :=
    ⟨nonce_uniform _ _,nonce_joint _ _⟩
  have ideal := linked_bound env hash split id
    (fun x hx => let h := (trial_support _ _ _).mp hx; ⟨h.1,h.2.2⟩)
    (ObservedFields d q a) (fun _ _ h => Origins.TranscriptReplay.valid env h)
    (fun _ hu h => Origins.TranscriptReplay.seen env hu h) fits
  rw [Rat.add_comm]
  exact Rat.le_trans real (Rat.add_le_add_right.mpr ideal)

open Origins.SessionProduct (law project)

public theorem digests (env : Conditional.Environment d plan en q)
    (hash : TranscriptHashSecurity (q.limits 1) ε)
    (fits : Fits d plan en q a (Digest d q a) (witnessed d q a)) (k : Nat) :
    (Origins.SessionProduct.law d.law q k).probability
      (fun x => Linked d plan en q a (Digest d q a) (project x) (tape x)) ≤ 2 * ε := by
  apply linked_bound env hash (Origins.SessionProduct.nonce_split d.law q k)
    (fun z => (z.1.1,z.2)) _ (witnessed d q a) (fun _ _ => witnessed_valid)
      (fun _ => witnessed_full env) fits
  intro x hx
  obtain ⟨hu,_,_,n⟩ := (Origins.SessionProduct.support d.law q k x).mp hx
  exact ⟨hu,n⟩

end TlsAuthentication.Foundations.Generator.Machine
