module

public import TlsAuthentication.Foundations.SignStageSelect
public import TlsAuthentication.Foundations.SignStagePrice
public import TlsAuthentication.Foundations.SignStageMass
import all TlsAuthentication.Foundations.SignRunDispatch
import all TlsAuthentication.Foundations.SignGatesColumns
import all TlsAuthentication.Foundations.SignRunHead
import all TlsAuthentication.Foundations.SignObsFields
import all TlsAuthentication.Foundations.SignObsCompile
import all TlsAuthentication.Foundations.SignBitsFields
import all TlsAuthentication.Foundations.SignBitsLogic
import all TlsAuthentication.Foundations.SignBitsClamp
import all TlsAuthentication.Foundations.SignOnlineBill

/-! # Actual program dispatch with a public server subroutine -/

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

/-- Only the service case uses the public replay subroutine. The index
of a disclosure is the actual wire value computed by the network. -/
@[expose] public noncomputable def stageMove (codes : Components)
    (row : A → Supported d plan q a z) (i : Nat) (r : Round) (u : A) : Oracle.Move :=
  match presentAt i (row u) with
  | none => idle
  | some xs =>
    if Source.control r xs = 5 then queriesWith codes row i u
    else if Source.control r xs = 6 then ⟨6,Source.index r xs,[],[]⟩
    else idle

public theorem move_exact (env : Conditional.Environment d plan en q)
    (ex : Responds codes.exchange) (routes : RoutesAtVisits d plan codes)
    (round : a.val[i]? = some r) (u : A) :
    (stageMove codes row i r u).index ≤ q.endpoint ∧
      Source.Same (publicAt row u) (stageMove codes row i r u) (needed i (row u)) := by
  have dispatch := stage_dispatch env (row u) round
  cases here : presentAt i (row u) with
  | none =>
    rw [here] at dispatch
    rw [stageMove,here]
    exact ⟨Nat.zero_le _,dispatch⟩
  | some xs =>
    by_cases tag : Source.control r xs = 5
    · simp only [stageMove,here,tag,↓reduceIte]
      have ok := queryWith_exact env ex routes (List.getElem?_eq_some_iff.mp round).choose (row u)
      exact ⟨ok.1.2.1,ok.2⟩
    by_cases rev : Source.control r xs = 6
    · simp only [stageMove,here,ServiceRun.dispatch,rev,↓reduceIte] at dispatch ⊢
      exact ⟨stage_reveal env _ round here rev,dispatch⟩
    simp only [stageMove,here,ServiceRun.dispatch,tag,rev,↓reduceIte] at dispatch ⊢
    exact ⟨Nat.zero_le _,dispatch⟩

@[expose] public def ServiceBits (codes : Components) (row : A → Supported d plan q a z)
    (i : Nat) (r : Round) (code : Code) :=
  ServerColumns q (fun u => gates (live i (row u)) code)
    (presentAt i ∘ row) r (stageMove codes row i r)

public theorem move_head (env : Conditional.Environment d plan en q)
    (ex : Responds codes.exchange) (routes : RoutesAtVisits d plan codes)
    (round : a.val[i]? = some r) (paid : fee first ≤ base)
    (frame : FrameWires (fun u => gates (live i (row u)) first) (presentAt i ∘ row) r)
    (service : ServiceBits codes row i r first) :
    MeasuredHead row i 5 base := by
  have agree := move_exact (row := row) env ex routes round
  refine ⟨fun u => (stageMove codes row i r u).index,?_,first,paid,
    columns_same (p := publicAt row) (m := stageMove codes row i r) (fun u => (agree u).2)
      (select_columns frame ?_ ?_ ?_ service)⟩
  · exact fun u active => ⟨(agree u).1,((agree u).2.2.resolve_left active).1⟩
  · intro u hu
    simp only [Function.comp_apply] at hu
    cases e : presentAt i (row u) with
    | none => rw [stageMove,e]; rfl
    | some => simp [e] at hu
  · rintro t no rev u ⟨yes,tag⟩
    simp only [Function.comp_apply] at yes tag
    cases e : presentAt i (row u) with
    | none => simp [e] at yes
    | some =>
      simp only [e,Option.getD_some] at tag
      simp only [stageMove,e,tag,no,rev,↓reduceIte]
      rfl
  rintro u ⟨yes,tag⟩
  simp only [Function.comp_apply] at yes tag ⊢
  cases e : presentAt i (row u) with
  | none => simp [e] at yes
  | some =>
    simp only [e,Option.getD_some] at tag
    simp [stageMove,e,tag]

/-- A stage in which no server transition reads the signing tape may
still contain arbitrary client operations and credential disclosures. -/
@[expose] public def QuietServer (row : A → Supported d plan q a z) (i : Nat) (r : Round) :=
  ∀ u, AtControl (presentAt i ∘ row) r 5 u → ¬ Contact i (row u)

public theorem quiet_bits (env : Conditional.Environment d plan en q)
    (ex : Responds codes.exchange) (routes : RoutesAtVisits d plan codes)
    (round : a.val[i]? = some r) (quiet : QuietServer row i r) (code : Code) :
    ServiceBits codes row i r code := by
  have off (u : A) (h : AtControl (presentAt i ∘ row) r 5 u) :
      (stageMove codes row i r u).tag = 7 := by
    rw [(move_exact env ex routes round u).2.1,
      inactive env (List.getElem?_eq_some_iff.mp round).choose _ (quiet u h)]
    rfl
  exact fun _ hf => idle_columns off hf

end TlsAuthentication.Foundations.Signatures.Order.Observed
