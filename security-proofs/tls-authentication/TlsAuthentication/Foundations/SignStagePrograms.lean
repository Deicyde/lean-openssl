module

public import TlsAuthentication.Foundations.SignStageAlign
import all TlsAuthentication.Foundations.SignGatesColumns
import all TlsAuthentication.Foundations.SignRunHead
import all TlsAuthentication.Foundations.SignObsFields
import all TlsAuthentication.Foundations.SignObsCompile
import all TlsAuthentication.Foundations.SignBitsFields
import all TlsAuthentication.Foundations.SignBitsLogic
import all TlsAuthentication.Foundations.SignBitsClamp
import all TlsAuthentication.Foundations.SignOnlineBill

/-! # Cases requiring no additional input construction -/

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

/-- Only physical probes of a round's control and directory number
enter the criterion. Constant gates and packet outputs are free here. -/
@[expose] public def Located (row : A → Supported d plan q a z) (i : Nat) (r : Round) : Prop :=
  i = 0 ∨ Aligned row i r ∨
    ((i = 1 ∨ (i = 2 ∧ ∀ u, ∃ k, Contact k (row u)) ∨
      (∀ u, ∃ bs, presentAt i (row u) = some bs)) ∧ (∀ j ∈ inputPins r, j < 763))

public theorem located_stage (env : Conditional.Environment d plan en q)
    (round : a.val[i]? = some r) (easy : Located row i r) :
    ∃ code, Stage row i r code := by
  rcases easy with rfl | aligned | ⟨active,early⟩
  · exact ⟨_,first_stage env round⟩
  · exact aligned_stage env round aligned
  rcases active with rfl | ⟨rfl,called⟩ | reached
  · exact second_stage env round early
  · apply public_stage env round _ early
    intro u
    obtain ⟨k,hk⟩ := called u
    exact third_present env _ hk
  exact public_stage env round reached early

public theorem located_ask (env : Conditional.Environment d plan en q)
    (round : a.val[i]? = some r) (easy : Located row i r) (quiet : QuietServer row i r) :
    Asked row i (stageBill q.endpoint r) := by
  obtain ⟨_,ready⟩ := located_stage env round easy
  exact quiet_ask env round ready quiet

public theorem irrelevant_ask (env : Conditional.Environment d plan en q)
    (round : a.val[i]? = some r) (off : ¬ Relevant row i) :
    Asked row i (stageBill q.endpoint r) := by
  obtain ⟨op,short,run⟩ := idle_ask_exact env (List.getElem?_eq_some_iff.mp round).choose off
  have low : 52 ≤ bill q.endpoint 0 3 := by unfold bill; omega
  exact ⟨op,Nat.le_trans short (Nat.le_trans low (Nat.le_add_left _ _)),run⟩

/-- The actual terminal fields use the same answer computation as before.
Every earlier relevant question in this case is supplied by network replay. -/
@[expose] public def TerminalFields (codes : Components) (row : A → Supported d plan q a z) :=
  Measured (live a.val.length ∘ row) (controls q (answersWith codes row)) 5 (finalBase q.endpoint) ∧
  Measured (live a.val.length ∘ row) (right 2048 (answersWith codes row)) 5 (finalBase q.endpoint)

public theorem stage_final (env : Conditional.Environment d plan en q)
    (ex : Responds codes.exchange) (routes : RoutesAtVisits d plan codes)
    (out : TerminalFields codes row) : Answered row (stageAnswer q.endpoint) := by
  obtain ⟨head,body⟩ := measured_last env ex routes out.1 out.2
  exact measured_answer env (stage_last_room env) head body

open Targets.Recorder

public theorem located_covers (env : Conditional.Environment d plan en q)
    (actions : ∀ i r, a.val[i]? = some r → Relevant (id : Supported d plan q a z → _) i →
      Located (id : Supported d plan q a z → _) i r ∧
      QuietServer (id : Supported d plan q a z → _) i r)
    (out : Answered (id : Supported d plan q a z → _) (stageAnswer q.endpoint)) :
    Covers d plan en q (instrument actual) a z := by
  refine stage_covers env (stage_bill env a) ?_ out
  intro i r round
  by_cases rel : Relevant (id : Supported d plan q a z → _) i
  · obtain ⟨easy,quiet⟩ := actions i r round rel
    exact located_ask env round easy quiet
  exact irrelevant_ask env round rel

end TlsAuthentication.Foundations.Signatures.Order.Observed
