module

public import TlsAuthentication.Foundations.SignStageAfter
public import TlsAuthentication.Foundations.SignStageBuild
public import TlsAuthentication.Foundations.SignStagePrefix
import all TlsAuthentication.Foundations.SignGatesColumns
import all TlsAuthentication.Foundations.SignRunHead
import all TlsAuthentication.Foundations.SignObsFields
import all TlsAuthentication.Foundations.SignObsCompile
import all TlsAuthentication.Foundations.SignBitsFields
import all TlsAuthentication.Foundations.SignBitsLogic
import all TlsAuthentication.Foundations.SignBitsClamp
import all TlsAuthentication.Foundations.SignOnlineBill

/-! # Removing the oracle success markers from a disclosure prefix -/

namespace TlsAuthentication.Foundations.Signatures.Order.Observed
open Targets Circuit Authority.Lookup BitsTest
open Authority.Machine (stack roundCode)
open Authority.Exact (atGate)
open Authority.Machine (Components Responds compute_suffix gate_count_fee trim_prefix)
open Authority.Packet.Fragments (fee)
open Online (Supported live needed)

variable {Ω S A : Type} {d : Deployment Ω S} {plan : ServicePlan S} {en : Enrollment Ω}
  {q : Resources} {a : d.Attacker} {z : Advice d} {depth base i : Nat}
  {row : A → Supported d plan q a z} {codes : Components}

variable {r : Round} {src : A → Bits} {past : A → Option Bits} {first extra : Code}

/-- The control is only checked at reached positions. -/
@[expose] public def PriorReveals (i : Nat) (u : Supported d plan q a z) : Prop :=
  ∀ t, t < i → ∀ s, a.val[t]? = some s → ∀ bs, presentAt t u = some bs → Source.control s bs = 6

/-- At most one extra marker per earlier round. -/
@[expose] public noncomputable def markers (u : Supported d plan q a z) (j : Nat) : Nat → Nat
  | 0 => 0
  | t+1 => if j < ((presentAt t u).getD []).length then markers u j t else t+1

public theorem markers_le (u : Supported d plan q a z) (j t : Nat) : markers u j t ≤ t := by
  induction t with
  | zero => exact Nat.le_refl _
  | succ t ih =>
    rw [markers]
    split <;> omega

public theorem aligned_history (env : Conditional.Environment d plan en q)
    (u : Supported d plan q a z) (round : a.val[i]? = some r) (prior : PriorReveals i u) :
    ∃ bs, presentAt i u = some bs ∧ (live i u).length = bs.length + i ∧
      ∀ j, wire (live i u) (j + markers u j i) = wire bs j := by
  induction i generalizing r with
  | zero =>
    refine ⟨live 0 u,stage_start env u round,rfl,fun j => ?_⟩
    rw [markers,Nat.add_zero]
  | succ i ih =>
    have hi := (List.getElem?_eq_some_iff.mp round).choose
    have prev := List.getElem?_eq_getElem (Nat.lt_of_succ_lt hi)
    obtain ⟨bs,here,width,agree⟩ := ih prev (fun t lt => prior t (Nat.lt_succ_of_lt lt))
    obtain ⟨tail,next,e⟩ := after_reveal env u prev here
      (prior i (Nat.lt_succ_self _) _ prev _ here)
    refine ⟨_,next,?_,?_⟩
    · rw [e,List.length_append,List.length_cons,List.length_append]
      omega
    intro j
    rw [markers,here,Option.getD_some,e]
    split
    · rename_i lt
      have bound := markers_le u j i
      rw [wire,wire,List.getElem?_append_left (by omega),List.getElem?_append_left lt]
      exact agree j
    · rename_i ge
      rw [wire,wire,List.getElem?_append_right (by omega),List.getElem?_append_right (by omega),
        show j + (i+1) - (live i u).length = (j-bs.length)+1 by omega]
      rfl


/-- A different offset may be used for every wire. The positions of
unreferenced boundaries are irrelevant. -/
@[expose] public def Aligned (row : A → Supported d plan q a z) (i : Nat) (r : Round) :=
  (∀ u, PriorReveals i (row u)) ∧
    ∀ j ∈ inputPins r, ∃ k, ∀ u, markers (row u) j i = k

public theorem aligned_stage (env : Conditional.Environment d plan en q)
    (round : a.val[i]? = some r) (ok : Aligned row i r) :
    ∃ code, Stage row i r code := by
  have history := fun u => aligned_history env (row u) round (ok.1 u)
  refine direct_stage (first := []) env round (Nat.zero_le _) ⟨1,?_⟩ ?_
  · intro u
    obtain ⟨_,here,_⟩ := history u
    rw [here]
    rfl
  intro j hj
  obtain ⟨k,hk⟩ := ok.2 j hj
  refine ⟨j+k+2,?_⟩
  intro u bs here
  obtain ⟨xs,h,_,eq⟩ := history u
  cases Option.some.inj (here.symm.trans h)
  rw [← hk u]
  exact eq j

public theorem public_stage (env : Conditional.Environment d plan en q)
    (round : a.val[i]? = some r) (reached : ∀ u, ∃ bs, presentAt i (row u) = some bs)
    (small : ∀ j ∈ inputPins r, j < 763) :
    ∃ code, Stage row i r code := by
  refine direct_stage (first := []) env round (Nat.zero_le _) ⟨1,?_⟩
    (public_hit (r := controlOnly r) env i row [] small)
  intro u
  obtain ⟨_,here⟩ := reached u
  rw [here]
  rfl

public theorem second_stage (env : Conditional.Environment d plan en q)
    (round : a.val[1]? = some r) (small : ∀ j ∈ inputPins r, j < 763) :
    ∃ code, Stage row 1 r code :=
  public_stage env round (fun u => second_present env (row u)) small

public theorem second_quiet (env : Conditional.Environment d plan en q)
    (round : a.val[1]? = some r) (small : ∀ j ∈ inputPins r, j < 763)
    (quiet : QuietServer row 1 r) :
    Asked row 1 (stageBill q.endpoint r) := by
  obtain ⟨_,ready⟩ := second_stage (row := row) env round small
  exact quiet_ask env round ready quiet

end TlsAuthentication.Foundations.Signatures.Order.Observed
