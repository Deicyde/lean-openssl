module

public import TlsAuthentication.Foundations.SignStageOffsets
public import TlsAuthentication.Foundations.SignStageService
import all TlsAuthentication.Foundations.SignGatesColumns
import all TlsAuthentication.Foundations.SignRunHead
import all TlsAuthentication.Foundations.SignObsFields
import all TlsAuthentication.Foundations.SignObsCompile
import all TlsAuthentication.Foundations.SignBitsFields
import all TlsAuthentication.Foundations.SignBitsLogic
import all TlsAuthentication.Foundations.SignBitsClamp
import all TlsAuthentication.Foundations.SignOnlineBill

/-! # Applying the per-round construction to the shared signing goal -/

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

open Targets.Recorder
variable {ε : Rat}

/-- One instruction that cannot be built even at its individual allowance. -/
@[expose] public def Miss (row : A → Supported d plan q a z) (i : Nat) (r : Round) :=
  a.val[i]? = some r ∧ Relevant row i ∧ ¬ Asked row i (stageBill q.endpoint r)

public theorem Miss.dichotomy (env : Conditional.Environment d plan en q)
    (miss : Miss row i r) :
    (¬ Located row i r ∧ ¬ BoundaryTests row i r ∧ ¬ ∃ code, Stage row i r code) ∨
    (¬ QuietServer row i r ∧ ∃ code, Stage row i r code ∧
      ¬ ServiceClasses row i r code ∧
      ∀ codes : Components, Responds codes.exchange → RoutesAtVisits d plan codes →
        ¬ ServiceBits codes row i r code) := by
  obtain ⟨round,_,fail⟩ := miss
  by_cases ok : ∃ code, Stage row i r code
  · obtain ⟨code,ready⟩ := ok
    exact .inr ⟨fun quiet => fail (quiet_ask env round ready quiet),code,ready,
      fun classes => fail (service_ask env round ready classes),
      fun _ ex routes bits => fail (ask_stage env ex routes round ready bits)⟩
  exact .inl ⟨fun easy => ok (located_stage env round easy),
    fun tests => ok (boundary_stage env round tests),ok⟩

public theorem all_questions (env : Conditional.Environment d plan en q)
    (no : ∀ i r, ¬ Miss row i r) :
    ∀ i r, a.val[i]? = some r → Asked row i (stageBill q.endpoint r) := by
  intro i r round
  by_cases h : Relevant row i
  · exact Classical.byContradiction fun fail => no i r ⟨round,h,fail⟩
  exact irrelevant_ask env round h

/-- A single advice cell has to evade both the old fixed-price construction
and the new construction charging the actual program. -/
public theorem residual_or_miss (env : Conditional.Environment d plan en q) (ε : Rat) :
    Residual d plan en q (instrument actual) ε ∨
    (0 < ε ∧ ε < 1 ∧ ∃ (a : d.Attacker) (z : Advice d),
      q.work < tableWork q (Signatures.rows d plan (instrument actual) q a z).length ∧
      ε < ((Signatures.rows d plan (instrument actual) q a z).length : Rat) * keyMassLimit ∧
      Hard (id : Supported d plan q a z → _) ∧
      (∀ codes : Components, codes.Fits q.endpoint → Responds codes.exchange →
        RoutesAtVisits d plan codes → ∀ depth base, Priced d.limits q depth base →
        ¬ ComputableFields codes (id : Supported d plan q a z → _) depth base) ∧
      ((¬ Answered (id : Supported d plan q a z → _) (stageAnswer q.endpoint)) ∨
        ∃ i r, Miss (id : Supported d plan q a z → _) i r)) := by
  apply Classical.or_iff_not_imp_right.mpr
  intro no pos small a z cost weight
  apply Classical.byContradiction
  intro fail
  refine no ⟨pos,small,a,z,cost,weight,?_,?_,?_⟩
  · exact fun _ _ paid => Classical.byContradiction fun ok => fail (covers env paid ok)
  · exact fun _ _ ex routes _ _ cap ok => fail (measured_covers env ex routes cap ok)
  apply Classical.or_iff_not_imp_left.mpr
  intro out
  apply Classical.byContradiction
  intro none
  exact fail (stage_covers env (stage_bill env a)
    (all_questions env fun i r miss => none ⟨i,r,miss⟩) (Classical.byContradiction out))

@[expose] public def FewTapes (row : A → Supported d plan q a z) (i : Nat) (r : Round) :=
  ∀ u v w, AtControl (presentAt i ∘ row) r 5 u →
    AtControl (presentAt i ∘ row) r 5 v → AtControl (presentAt i ∘ row) r 5 w →
    wire (live i (row u)) = wire (live i (row v)) ∨
    wire (live i (row u)) = wire (live i (row w)) ∨
    wire (live i (row v)) = wire (live i (row w))

@[expose] public def Direct (row : A → Supported d plan q a z) (i : Nat) (r : Round) :=
  ((Located row i r ∨ BoundaryTests row i r) ∧ (QuietServer row i r ∨ FewTapes row i r)) ∨
  (∃ code, Stage row i r code ∧ ServiceClasses row i r code)

public theorem direct_ask (env : Conditional.Environment d plan en q)
    (round : a.val[i]? = some r) (ok : Direct row i r) :
    Asked row i (stageBill q.endpoint r) := by
  rcases ok with ⟨input,output⟩ | ⟨_,ready,classes⟩
  · obtain ⟨_,ready⟩ := input.elim (located_stage env round) (boundary_stage env round)
    exact output.elim (quiet_ask env round ready) (two_service_tapes env round ready)
  exact service_ask env round ready classes

public theorem Miss.service (env : Conditional.Environment d plan en q)
    (miss : Miss row i r) (ready : Stage row i r first) :
    ¬ QuietServer row i r ∧ ¬ ServiceClasses row i r first ∧
    ∃ u v w, AtControl (presentAt i ∘ row) r 5 u ∧ AtControl (presentAt i ∘ row) r 5 v ∧
      AtControl (presentAt i ∘ row) r 5 w ∧
      wire (live i (row u)) ≠ wire (live i (row v)) ∧
      wire (live i (row u)) ≠ wire (live i (row w)) ∧
      wire (live i (row v)) ≠ wire (live i (row w)) := by
  obtain ⟨round,_,fail⟩ := miss
  refine ⟨fun h => fail (quiet_ask env round ready h),
    fun h => fail (service_ask env round ready h),?_⟩
  apply Classical.byContradiction
  intro no
  apply fail
  apply two_service_tapes env round ready
  intro u v w hu hv hw
  apply Classical.or_iff_not_imp_left.mpr
  intro uv
  apply Classical.or_iff_not_imp_left.mpr
  intro uw
  exact Classical.byContradiction fun vw => no ⟨u,v,w,hu,hv,hw,uv,uw,vw⟩

public theorem staged_residual (env : Conditional.Environment d plan en q)
    (build : 0 < ε → ε < 1 → ∀ (a : d.Attacker) (z : Advice d),
      q.work < tableWork q (Signatures.rows d plan (instrument actual) q a z).length →
      ε < ((Signatures.rows d plan (instrument actual) q a z).length : Rat) * keyMassLimit →
      Hard (id : Supported d plan q a z → _) →
      ∀ codes : Components, codes.Fits q.endpoint → Responds codes.exchange →
      RoutesAtVisits d plan codes →
      TerminalFields codes (id : Supported d plan q a z → _) ∧
      ∀ i r, a.val[i]? = some r → Relevant (id : Supported d plan q a z → _) i →
        ¬ Direct (id : Supported d plan q a z → _) i r →
        ∃ code, Stage (id : Supported d plan q a z → _) i r code ∧
          ServiceBits codes (id : Supported d plan q a z → _) i r code) :
    Residual d plan en q (instrument actual) ε := by
  rcases residual_or_miss env ε with done | ⟨pos,small,a,z,cost,weight,hard,_,fail⟩
  · exact done
  obtain ⟨codes,ok,ex,routes⟩ := routes_exist env
  obtain ⟨out,other⟩ := build pos small a z cost weight hard codes ok ex routes
  obtain ⟨i,r,round,rel,miss⟩ := fail.resolve_left (fun h => h (stage_final env ex routes out))
  obtain ⟨_,ready,bits⟩ := other i r round rel (fun easy => miss (direct_ask env round easy))
  exact (miss (ask_stage env ex routes round ready bits)).elim

end TlsAuthentication.Foundations.Signatures.Order.Observed
