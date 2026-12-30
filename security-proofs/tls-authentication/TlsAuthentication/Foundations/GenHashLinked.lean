module

public import TlsAuthentication.Foundations.GenExecDigest
import all TlsAuthentication.Foundations.GenExecHash
import all TlsAuthentication.Foundations.SessionUnion
import all TlsAuthentication.Foundations.DrawDictionaryFlight

/-! # Two transcript players on supported sections

Each nonempty section has a single eligible player fixed by the advice
and the partition bit. The probability proof only needs that player's
success on the section. The existing table compiler is one way to supply
the players.
-/

namespace TlsAuthentication.Foundations.Generator.Machine
open Targets Composition Experiment Circuit Spec.TlsConn Recorder.Progress
open Origins.SessionProduct (Split)
open Origins.TranscriptReplay (select select_spec Fields Represents)
open Dictionary (nonce)

variable {Ω S : Type} {d : Deployment Ω S} {plan : ServicePlan S} {en : Enrollment Ω}
  {q : Resources} {a : d.Attacker} {P : Ω → Prop} {ε : Rat} {e : Advantages}
  {depth base : Nat}

@[expose] public def HashParts (d : Deployment Ω S) (plan : ServicePlan S) (en : Enrollment Ω)
    (q : Resources) (a : d.Attacker) (P : Ω → Prop) : Prop :=
  ∃ f : Partition Ω, ∀ z, d.law.support z.1 → z.2.length = q.draws - 32 → ∀ i,
    (∃ u, d.law.support u ∧ sectionOf d plan en q a P f i z u) →
    ∃ p, Oracle.Eligible (q.limits 1) p ∧
      ∀ u, d.law.support u → sectionOf d plan en q a P f i z u → TranscriptHash.Win (nonce d a u) p

private theorem slice_length {z : Ω × Bytes} {u : Ω} (s : Slice d plan en q a P z u) :
    (nonce d a u).length = 32 := by
  obtain ⟨_,_,_,⟨_,view,last,t,b,w,done,cap,_,_⟩,_⟩ := s
  have seen : ∃ bs, Dictionary.Occurs d a u bs := ⟨_,view,last,t,b,w,done,cap,rfl⟩
  rw [nonce,dite_eq_left seen]
  obtain ⟨_,_,_,_,_,_,recorded,eq⟩ := seen.choose_spec
  rw [← eq]
  exact Origins.firstRandom_length recorded

public theorem parts_of_fits (fields : Bytes → Fields → Prop)
    (valid : ∀ bs f, fields bs f → Represents bs f)
    (full : ∀ u, d.law.support u → P u → ∃ f, fields (nonce d a u) f)
    (fits : Fits d plan en q a P fields) : HashParts d plan en q a P := by
  obtain ⟨f,paid⟩ := fits
  refine ⟨f,?_⟩
  rintro z hz len i ⟨u,hu,s,rfl⟩
  obtain ⟨p,ok,win⟩ := Origins.TranscriptReplay.compile (law := d.law)
    (P := sectionOf d plan en q a P f (f z u) z) (N := nonce d a) (F := select fields)
    (fun _ _ h => slice_length h.1) (fun v hv h => valid _ _ (select_spec (full v hv h.1.1)))
  exact ⟨p,⟨ok.1,Nat.le_trans ok.2 (paid z hz len u hu s)⟩,win⟩

variable {Ξ Z : Type} {advice : Ξ → Z} {challenge : Ξ → Bytes} {law : Law Ξ}

public theorem linked_parts (env : Conditional.Environment d plan en q)
    (hash : TranscriptHashSecurity (q.limits 1) ε)
    (split : Split law advice challenge 32)
    (index : Z → Ω × Bytes)
    (good : ∀ x, law.support x → d.law.support (index (advice x)).1 ∧
      (index (advice x)).2.length = q.draws - 32)
    (parts : HashParts d plan en q a P) :
    law.probability (fun x =>
      let z := index (advice x)
      Linked d plan en q a P z.1 (challenge x ++ z.2)) ≤ 2 * ε := by
  obtain ⟨f,players⟩ := parts
  let hit (i : Bool) (z : Z) (x : Ξ) :=
    d.law.support (index z).1 ∧ (index z).2.length = q.draws - 32 ∧
      ∃ u, d.law.support u ∧ sectionOf d plan en q a P f i (index z) u ∧
        nonce d a u = challenge x
  have half (i : Bool) : law.probability (fun x => hit i (advice x) x) ≤ ε := by
    refine law.selection_bound_of_joint advice challenge _ (hit i) ε
      (fun _ _ h => h) ?_ split.joint ?_
    · intro z
      by_cases live : ∃ x, hit i z x
      · obtain ⟨_,hz,len,u,hu,h,_⟩ := live
        obtain ⟨p,ok,win⟩ := players _ hz len i ⟨u,hu,h⟩
        refine Rat.le_trans (Origins.event_le _ ?_) (hash Ξ law challenge split.uniform p ok)
        rintro x _ ⟨_,_,v,hv,s,eq⟩
        rw [← eq]
        exact win v hv s
      · refine Rat.le_trans (Origins.event_le _ ?_)
          (hash Ξ law challenge split.uniform _ (blank env))
        exact fun x _ h => (live ⟨x,h⟩).elim
    · intro z x y _ _ eq
      unfold hit
      rw [eq]
  rw [show (2 : Rat) = 1+1 by decide +kernel,Rat.add_mul,Rat.one_mul]
  refine Origins.event_union law ?_ (half false) (half true)
  intro x hx ok
  obtain ⟨hz,len⟩ := good x hx
  obtain ⟨u,hu,s,eq⟩ :=
    (slice_exact env hz (split.uniform.1 x hx) (index (advice x)).2).mp ok
  cases tag : f (index (advice x)) u with
  | false => exact .inl ⟨hz,len,u,hu,⟨s,tag⟩,eq⟩
  | true => exact .inr ⟨hz,len,u,hu,⟨s,tag⟩,eq⟩

open Origins (SignedOmission)
open Origins.TranscriptReplay (joint)
open Dictionary (Hit)

public theorem omission_parts (env : Conditional.Environment d plan en q)
    (gen : GeneratorSecurity d plan en q.generator e.generator)
    (hash : TranscriptHashSecurity (q.limits 1) e.hash)
    (paid : Affordable q depth base)
    (easy : ¬ Hard d plan en q a (Hit d q a SignedOmission) depth base)
    (parts : HashParts d plan en q a (Hit d q a SignedOmission)) :
    d.law.probability (Hit d q a SignedOmission) ≤ e.generator + 2 * e.hash := by
  have real := compare env gen (Origins.TranscriptReplay.product env)
    (fun _ _ h => offered_hit h) paid easy
  have split : Split (joint d q) (fun x => (x.1,x.2.2)) (fun x => x.2.1) 32 :=
    ⟨nonce_uniform _ _,nonce_joint _ _⟩
  have ideal := linked_parts env hash split id
    (fun x hx => let h := (trial_support _ _ _).mp hx; ⟨h.1,h.2.2⟩) parts
  rw [Rat.add_comm]
  exact Rat.le_trans real (Rat.add_le_add_right.mpr ideal)

open Origins.SessionProduct (project)

public theorem digests_parts (env : Conditional.Environment d plan en q)
    (hash : TranscriptHashSecurity (q.limits 1) ε)
    (parts : HashParts d plan en q a (Digest d q a)) (k : Nat) :
    (Origins.SessionProduct.law d.law q k).probability
      (fun x => Linked d plan en q a (Digest d q a) (project x) (tape x)) ≤ 2 * ε := by
  apply linked_parts env hash (Origins.SessionProduct.nonce_split d.law q k)
    (fun z => (z.1.1,z.2)) _ parts
  intro x hx
  obtain ⟨hu,_,_,n⟩ := (Origins.SessionProduct.support d.law q k x).mp hx
  exact ⟨hu,n⟩

end TlsAuthentication.Foundations.Generator.Machine
