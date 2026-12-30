module

public import TlsAuthentication.Foundations.GenExecHashCost
public import TlsAuthentication.Foundations.SessionProductLaw
public import TlsAuthentication.Foundations.DigestCells
import all TlsAuthentication.Foundations.SessionUnion

/-!
# Transcript replay under independent advice

The challenge and advice need only satisfy the split law. For each
advice value, a single fixed player can replay every matching key in
its budgeted cell. No independence of the rows within a cell is used.
-/

namespace TlsAuthentication.Foundations.Generator.Machine
open Targets Composition Origins Origins.TranscriptReplay

variable {Ω S Z Ξ : Type} {d : Deployment Ω S} {plan : ServicePlan S}
  {en : Enrollment Ω} {q : Resources} {ε : Rat} {law : Law Ξ}
  {advice : Ξ → Z} {challenge : Ξ → Bytes}

private theorem blank (env : Conditional.Environment d plan en q) :
    Oracle.Eligible (q.limits 1)
      ⟨[],⟨TranscriptReplay.empty,TranscriptReplay.empty⟩⟩ := by
  refine ⟨Nat.zero_le _,?_⟩
  change 0 + (TranscriptReplay.empty.size + TranscriptReplay.empty.size) ≤ q.work
  have size : TranscriptReplay.empty.size = 26 := by decide +kernel
  have low := env.cost.size.network
  have large := env.cost.traffic
  have cost := Nat.le_trans (Nat.mul_le_mul_left q.endpoint
    (Nat.succ_le_succ env.cost.depth)) env.cost.simulation
  omega

public theorem hash_bound (env : Conditional.Environment d plan en q)
    (hash : TranscriptHashSecurity (q.limits 1) ε)
    (split : SessionProduct.Split law advice challenge 32)
    (fields : Bytes → Fields → Prop) (valid : ∀ bs f, fields bs f → Represents bs f)
    (cell : Z → Ω → Prop) (key : Ω → Bytes)
    (full : ∀ z u, d.law.support u → cell z u → ∃ f, fields (key u) f) :
    law.probability (fun x =>
      work d.law (cell (advice x)) key (select fields) ≤ q.work ∧
      ∃ u, d.law.support u ∧ cell (advice x) u ∧ key u = challenge x) ≤ ε := by
  let hit (z : Z) (x : Ξ) :=
    work d.law (cell z) key (select fields) ≤ q.work ∧
      ∃ u, d.law.support u ∧ cell z u ∧ key u = challenge x
  refine law.selection_bound_of_joint advice challenge _ hit ε
    (fun _ _ h => h) ?_ split.joint ?_
  · intro z
    by_cases paid : work d.law (cell z) key (select fields) ≤ q.work
    · let short := fun u => cell z u ∧ (key u).length = 32
      have sub : ∀ u, short u → cell z u := fun _ h => h.1
      have fits := Nat.le_trans (work_mono (law := d.law) sub key (select fields)) paid
      obtain ⟨player,price,win⟩ := TranscriptReplay.compile (law := d.law)
        (P := short) (N := key) (F := select fields) (fun _ _ yes => yes.2)
        (fun u hu yes => valid _ _ (select_spec (full z u hu yes.1)))
      have eligible : Oracle.Eligible (q.limits 1) player :=
        ⟨price.1,Nat.le_trans price.2 fits⟩
      refine Rat.le_trans (event_le law ?_) (hash Ξ law challenge split.uniform player eligible)
      rintro x hx ⟨_,u,hu,yes,eq⟩
      rw [← eq]
      exact win u hu ⟨yes,by rw [eq]; exact split.uniform.1 x hx⟩
    · refine Rat.le_trans (event_le law ?_) (hash Ξ law challenge split.uniform _ (blank env))
      exact fun _ _ h => (paid h.1).elim
  · intro z x y _ _ eq
    unfold hit
    rw [eq]

/-- Each half is charged only when the corresponding cell fits.
There is no disjointness requirement on the two families of rows. -/
public theorem hash_pair (env : Conditional.Environment d plan en q)
    (hash : TranscriptHashSecurity (q.limits 1) ε)
    (split : SessionProduct.Split law advice challenge 32)
    (fields : Bytes → Fields → Prop) (valid : ∀ bs f, fields bs f → Represents bs f)
    (cell : Bool → Z → Ω → Prop) (key : Ω → Bytes)
    (full : ∀ i z u, d.law.support u → cell i z u → ∃ f, fields (key u) f) :
    law.probability (fun x => ∃ i,
      work d.law (cell i (advice x)) key (select fields) ≤ q.work ∧
      ∃ u, d.law.support u ∧ cell i (advice x) u ∧ key u = challenge x) ≤ 2 * ε := by
  rw [show (2 : Rat) = 1+1 by decide +kernel,Rat.add_mul,Rat.one_mul]
  refine event_union law ?_
    (hash_bound env hash split fields valid (cell false) key (full false))
    (hash_bound env hash split fields valid (cell true) key (full true))
  rintro x hx ⟨i,yes⟩
  cases i with
  | false => exact .inl yes
  | true => exact .inr yes

/-- It suffices to fund cells that actually match the challenge on
the support of the split law. -/
public theorem hash_covered (env : Conditional.Environment d plan en q)
    (hash : TranscriptHashSecurity (q.limits 1) ε)
    (split : SessionProduct.Split law advice challenge 32)
    (fields : Bytes → Fields → Prop) (valid : ∀ bs f, fields bs f → Represents bs f)
    (cell : Bool → Z → Ω → Prop) (key : Ω → Bytes)
    (full : ∀ i z u, d.law.support u → cell i z u → ∃ f, fields (key u) f)
    (fit : ∀ x, law.support x → ∀ i u, d.law.support u → cell i (advice x) u →
      key u = challenge x → work d.law (cell i (advice x)) key (select fields) ≤ q.work) :
    law.probability (fun x => ∃ i u,
      d.law.support u ∧ cell i (advice x) u ∧ key u = challenge x) ≤ 2 * ε := by
  refine Rat.le_trans (event_le law ?_) (hash_pair env hash split fields valid cell key full)
  rintro x hx ⟨i,u,hu,yes,eq⟩
  exact ⟨i,fit x hx i u hu yes eq,u,hu,yes,eq⟩

public theorem hash_twice (env : Conditional.Environment d plan en q)
    (hash : TranscriptHashSecurity (q.limits 1) ε)
    (split : SessionProduct.Split law advice challenge 32)
    (fields : Bytes → Fields → Prop) (valid : ∀ bs f, fields bs f → Represents bs f)
    (cell : Bool → Z → Ω → Prop) (key : Ω → Bytes)
    (full : ∀ i z u, d.law.support u → cell i z u → ∃ f, fields (key u) f)
    (fit : ∀ i z, work d.law (cell i z) key (select fields) ≤ q.work) :
    law.probability (fun x => ∃ i u,
      d.law.support u ∧ cell i (advice x) u ∧ key u = challenge x) ≤ 2 * ε :=
  hash_covered env hash split fields valid cell key full (fun _ _ i _ _ _ _ => fit i _)

end TlsAuthentication.Foundations.Generator.Machine
