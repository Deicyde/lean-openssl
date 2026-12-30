module

public import TlsAuthentication.Foundations.SignStagePrograms
public import TlsAuthentication.Foundations.SignStageSearch
import all TlsAuthentication.Foundations.SignGatesColumns
import all TlsAuthentication.Foundations.SignRunHead
import all TlsAuthentication.Foundations.SignObsFields
import all TlsAuthentication.Foundations.SignObsCompile
import all TlsAuthentication.Foundations.SignBitsFields
import all TlsAuthentication.Foundations.SignBitsLogic
import all TlsAuthentication.Foundations.SignBitsClamp
import all TlsAuthentication.Foundations.SignOnlineBill

/-! # Variable-length disclosure histories on the live oracle tape -/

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

/-- Only comparisons of earlier boundaries against actually used input
positions are required. The widths can be different on every row. -/
@[expose] public def BoundaryTests (row : A → Supported d plan q a z) (i : Nat) (r : Round) :=
  (∀ u, PriorReveals i (row u)) ∧ ∃ (first : Code) (depth : Nat),
    i < 2^depth ∧ fee first + 2 * (gatesFor (depth+1) * (inputPins r).length) *
      (natBits (q.endpoint*q.endpoint+q.endpoint)).length ≤ q.endpoint/8 ∧
    ∀ j ∈ inputPins r, ∀ k, k < i → ∃ pin, ∀ u,
      wire (gates (live i (row u)) first) pin =
        decide (((presentAt k (row u)).getD []).length ≤ j)

public theorem boundary_stage (env : Conditional.Environment d plan en q)
    (round : a.val[i]? = some r) (bound : BoundaryTests row i r) :
    ∃ code, Stage row i r code := by
  obtain ⟨prior,code,depth,le,paid,probes⟩ := bound
  refine sparse_stage env round paid ⟨code.length+1,?_⟩
    (fun j hj => length_probe env round prior code j le (probes j hj))
  intro u
  obtain ⟨_,here,_⟩ := aligned_history env (row u) round (prior u)
  rw [here]
  exact wire_after (false :: true :: live i (row u)) code 1

/-- For a round following a disclosure, only the side of the public
input boundary containing each operand matters. -/
public theorem after_first_stage (env : Conditional.Environment d plan en q)
    {firstRound : Round} (prev : a.val[0]? = some firstRound)
    (round : a.val[1]? = some r)
    (reveal : ∀ u, Source.control firstRound (live 0 (row u)) = 6)
    (stable : ∀ j ∈ inputPins r,
      (∀ u, j < (live 0 (row u)).length) ∨ (∀ u, (live 0 (row u)).length ≤ j)) :
    ∃ code, Stage row 1 r code := by
  apply aligned_stage env round
  constructor
  · intro u t ht s found bs here
    have h : t = 0 := by omega
    subst t
    cases Option.some.inj (found.symm.trans prev)
    cases Option.some.inj (here.symm.trans (stage_start env _ prev))
    exact reveal u
  intro j hj
  rcases stable j hj with before | after
  · refine ⟨0,fun u => ?_⟩
    rw [markers,stage_start env _ prev,Option.getD_some,ite_eq_left (before u),markers]
  refine ⟨1,fun u => ?_⟩
  rw [markers,stage_start env _ prev,Option.getD_some,ite_eq_right (Nat.not_lt.mpr (after u))]

end TlsAuthentication.Foundations.Signatures.Order.Observed
