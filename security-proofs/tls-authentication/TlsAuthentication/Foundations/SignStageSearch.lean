module

public import TlsAuthentication.Foundations.SignStageAlign
public import TlsAuthentication.Foundations.SignStageSplit

/-!
# Selecting a history wire after a variable number of disclosures

The comparison at each internal node tests whether an earlier history
already contained the requested position. The leaf reads the corresponding
wire of the live input, shifted by the number of preceding success bits.
-/

namespace TlsAuthentication.Foundations.Signatures.Order.Observed
open Targets Circuit Authority.Lookup
open Online (Supported live)

variable {A : Type} {i depth : Nat}

/-- The choices are indexed from zero through `i`, inclusive. Each branch
halves the range still possible for the current sample. -/
public theorem search_probe {input : A → Bits} {want : A → Bool} {index : A → Nat}
    {check : A → Prop} (le : i < 2^depth)
    (bounded : ∀ u, check u → index u ≤ i)
    (test : ∀ k, k < i → ∃ pin, ∀ u, wire (input u) pin = decide (k < index u))
    (read : ∀ k, k ≤ i → ∃ pin, ∀ u, check u → index u = k → wire (input u) pin = want u) :
    BitsTest.Reads input want (depth+1) check := by
  suffices go : ∀ lo, lo ≤ i → ∀ care : A → Prop,
      (∀ u, care u → check u ∧ lo ≤ index u ∧ index u < lo + 2^depth) →
      BitsTest.Reads input want (depth+1) care by
    exact go 0 (Nat.zero_le _) check fun u hu =>
      ⟨hu,Nat.zero_le _,Nat.lt_of_le_of_lt (bounded u hu) (by omega)⟩
  clear le
  induction depth with
  | zero =>
    intro lo low care range
    obtain ⟨pin,ok⟩ := read lo low
    apply read_bit pin (by decide)
    intro u hu
    obtain ⟨good,h₁,h₂⟩ := range u hu
    exact ok u good (by omega)
  | succ depth ih =>
    intro lo low care range
    rw [Nat.pow_succ] at range
    have pos : 0 < 2^depth := Nat.pow_pos (by decide)
    by_cases split : lo + 2^depth - 1 < i
    · obtain ⟨pin,ok⟩ := test _ split
      refine ⟨pin,?_⟩
      intro b
      cases b with
      | false =>
        apply ih lo low
        rintro u ⟨hu,bit⟩
        obtain ⟨good,h₁,h₂⟩ := range u hu
        rw [ok] at bit
        have := of_decide_eq_false bit
        exact ⟨good,h₁,by omega⟩
      | true =>
        apply ih (lo + 2^depth) (by omega)
        rintro u ⟨hu,bit⟩
        obtain ⟨good,h₁,h₂⟩ := range u hu
        rw [ok] at bit
        have := of_decide_eq_true bit
        exact ⟨good,by omega,by omega⟩
    apply reads_weaken (depth := depth+1) _ (Nat.le_succ _)
    apply ih lo low
    intro u hu
    obtain ⟨good,h₁,h₂⟩ := range u hu
    have := bounded u good
    exact ⟨good,h₁,by omega⟩

variable {Ω S : Type} {d : Deployment Ω S} {plan : ServicePlan S} {en : Enrollment Ω}
  {q : Resources} {a : d.Attacker} {z : Advice d} {r : Round}
  {row : A → Supported d plan q a z}

public theorem marker_probe (env : Conditional.Environment d plan en q)
    (round : a.val[i]? = some r) (prior : ∀ u, PriorReveals i (row u))
    (first : Code) (j : Nat) (le : i < 2^depth)
    (test : ∀ k, k < i → ∃ pin, ∀ u,
      wire (gates (live i (row u)) first) pin = decide (k < markers (row u) j i)) :
    BitsTest.Reads (fun u => gates (live i (row u)) first)
      (fun u => wire ((presentAt i (row u)).getD []) j) (depth+1)
      (fun u => (presentAt i (row u)).isSome) := by
  apply search_probe (index := fun u => markers (row u) j i) le
    (fun u _ => markers_le (row u) j i) test
  intro k _
  refine ⟨first.length + (j+k+2),?_⟩
  intro u _ e
  obtain ⟨bs,here,_,agree⟩ := aligned_history env (row u) round (prior u)
  rw [here,Option.getD_some,← e]
  exact (wire_after (false :: true :: live i (row u)) first (j + markers (row u) j i + 2)).trans
    (agree j)

public theorem history_length_le (env : Conditional.Environment d plan en q)
    (u : Supported d plan q a z) (round : a.val[i]? = some r) (prior : PriorReveals i u)
    {k : Nat} (le : k ≤ i) :
    ((presentAt k u).getD []).length ≤ ((presentAt i u).getD []).length := by
  induction i generalizing r with
  | zero => cases Nat.eq_zero_of_le_zero le; exact Nat.le_refl _
  | succ i ih =>
    rcases Nat.eq_or_lt_of_le le with rfl | before
    · exact Nat.le_refl _
    have hi := (List.getElem?_eq_some_iff.mp round).choose
    have prev := List.getElem?_eq_getElem (Nat.lt_of_succ_lt hi)
    have earlier : PriorReveals i u := fun t lt => prior t (Nat.lt_succ_of_lt lt)
    obtain ⟨bs,here,_⟩ := aligned_history env u prev earlier
    obtain ⟨tail,next,_⟩ := after_reveal env u prev here
      (prior i (Nat.lt_succ_self _) _ prev _ here)
    apply Nat.le_trans (ih prev earlier (Nat.le_of_lt_succ before))
    rw [here,next,Option.getD_some,Option.getD_some,List.length_append]
    exact Nat.le_add_right _ _

/-- For a prior disclosure, the success bit is counted precisely when
the requested position was outside that disclosure's incoming history. -/
public theorem marker_iff (env : Conditional.Environment d plan en q)
    (u : Supported d plan q a z) (round : a.val[i]? = some r) (prior : PriorReveals i u)
    (j : Nat) {k : Nat} (lt : k < i) :
    k < markers u j i ↔ ((presentAt k u).getD []).length ≤ j := by
  induction i generalizing r with
  | zero => omega
  | succ i ih =>
    have hi := (List.getElem?_eq_some_iff.mp round).choose
    have prev := List.getElem?_eq_getElem (Nat.lt_of_succ_lt hi)
    have earlier : PriorReveals i u := fun t h => prior t (Nat.lt_succ_of_lt h)
    rw [markers]
    split
    · rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ lt) with rfl | before
      · have := markers_le u j k
        omega
      exact ih prev earlier before
    have := history_length_le env u prev earlier (Nat.le_of_lt_succ lt)
    omega

public theorem length_probe (env : Conditional.Environment d plan en q)
    (round : a.val[i]? = some r) (prior : ∀ u, PriorReveals i (row u))
    (first : Code) (j : Nat) (le : i < 2^depth)
    (test : ∀ k, k < i → ∃ pin, ∀ u,
      wire (gates (live i (row u)) first) pin =
        decide (((presentAt k (row u)).getD []).length ≤ j)) :
    BitsTest.Reads (fun u => gates (live i (row u)) first)
      (fun u => wire ((presentAt i (row u)).getD []) j) (depth+1)
      (fun u => (presentAt i (row u)).isSome) := by
  apply marker_probe env round prior first j le
  intro k lt
  obtain ⟨pin,ok⟩ := test k lt
  refine ⟨pin,fun u => ?_⟩
  simp only [ok,marker_iff env (row u) round (prior u) j lt]

end TlsAuthentication.Foundations.Signatures.Order.Observed
