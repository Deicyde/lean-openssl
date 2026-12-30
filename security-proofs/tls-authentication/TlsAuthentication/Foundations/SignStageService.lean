module

public import TlsAuthentication.Foundations.SignStageBuild
import all TlsAuthentication.Foundations.SignGatesColumns
import all TlsAuthentication.Foundations.SignRunReplay
import all TlsAuthentication.Foundations.SignRunCursor
import all TlsAuthentication.Foundations.SignRunDispatch
import all TlsAuthentication.Foundations.SignObsFields
import all TlsAuthentication.Foundations.SignObsInput
import all TlsAuthentication.Foundations.SignBitsFields
import all TlsAuthentication.Foundations.SignBitsLogic
import all TlsAuthentication.Foundations.SignOnline

/-!
# One extra probe for two classes of service requests

At service visits only the public profile, the current request and its
selected slot matter. A probe that identifies these three values suffices
for all columns. Client and disclosure rows share the same instruction.
-/

namespace TlsAuthentication.Foundations.Signatures.Order.Observed
open Targets Circuit Authority.Lookup BitsTest
open Online (Supported live needed)
open ServiceRun (cached current requestsBefore clipped dispatch)

variable {Ω S A : Type} {d : Deployment Ω S} {plan : ServicePlan S} {en : Enrollment Ω}
  {q : Resources} {a : d.Attacker} {z : Advice d} {i : Nat}
  {row : A → Supported d plan q a z} {r : Round} {first : Code}

@[expose] public noncomputable def serviceContext (row : A → Supported d plan q a z)
    (i : Nat) (r : Round) (u : A) : PublicInput × ServiceRun.Request × Service.Slot :=
  let p := publicAt row u
  let past := (presentAt i (row u)).getD []
  let ask := current r past
  let prior := requestsBefore a.val i (initialBits p) past
  (p,ask,cached plan p prior ask.1)

@[expose] public def ServiceClasses (row : A → Supported d plan q a z)
    (i : Nat) (r : Round) (first : Code) : Prop :=
  ∃ j, ∀ u v, AtControl (presentAt i ∘ row) r 5 u → AtControl (presentAt i ∘ row) r 5 v →
    wire (gates (live i (row u)) first) j = wire (gates (live i (row v)) first) j →
      serviceContext row i r u = serviceContext row i r v

private theorem control_ext {m : A → Oracle.Move} {f : Bit A} {u v : A}
    (hf : f ∈ controls q m) (eq : m u = m v) : f.value u = f.value v := by
  rcases List.mem_append.mp hf with fixed | body
  · rcases List.mem_append.mp fixed with tag | idx
    · obtain ⟨j,rfl⟩ := List.mem_ofFn.mp tag
      simp only [eq]
    obtain ⟨b,mem,rfl⟩ := List.mem_map.mp idx
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp mem
    simp only [restrict,eq]
  obtain ⟨b,mem,rfl⟩ := List.mem_map.mp body
  rcases List.mem_cons.mp mem with rfl | digestBit
  · simp only [restrict,wide,eq]
  obtain ⟨_,_,entry⟩ := List.mem_flatMap.mp digestBit
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp entry
  simp only [restrict,BitsTest.octet,eq]

private def combine (r : Round) (past : Option Bits) (service : Oracle.Move) : Oracle.Move :=
  match past with
  | none => idle
  | some xs =>
    if Source.control r xs = 5 then service
    else if Source.control r xs = 6 then ⟨6,Source.index r xs,[],[]⟩
    else idle

private theorem combine_eq {m : A → Oracle.Move} {u : A}
    (h : AtControl (presentAt i ∘ row) r 5 u) :
    combine r (presentAt i (row u)) (m u) = m u := by
  obtain ⟨yes,tag⟩ := h
  simp only [Function.comp_apply] at yes tag
  rw [found_past yes,combine,ite_eq_left tag]

private theorem class_ask (env : Conditional.Environment d plan en q)
    (round : a.val[i]? = some r) (ready : Stage row i r first)
    (m : A → Oracle.Move)
    (agree : ∀ u, (m u).index ≤ q.endpoint ∧
      Source.Same (publicAt row u) (m u) (needed i (row u)))
    (uniform : ∃ j, ∀ u v, AtControl (presentAt i ∘ row) r 5 u →
      AtControl (presentAt i ∘ row) r 5 v →
      wire (gates (live i (row u)) first) j = wire (gates (live i (row v)) first) j → m u = m v) :
    Asked row i (stageBill q.endpoint r) := by
  let out := fun u => combine r (presentAt i (row u)) (m u)
  have exactMove (u : A) : (out u).index ≤ q.endpoint ∧
      Source.Same (publicAt row u) (out u) (needed i (row u)) := by
    have eq := stage_dispatch env (row u) round
    unfold out combine
    cases hit : presentAt i (row u) with
    | none =>
      rw [hit] at eq
      exact ⟨Nat.zero_le _,eq⟩
    | some bs =>
      by_cases service : Source.control r bs = 5
      · simp only [service,↓reduceIte]
        exact agree u
      by_cases reveal : Source.control r bs = 6
      · simp only [hit,dispatch,reveal,↓reduceIte] at eq ⊢
        exact ⟨stage_reveal env _ round hit reveal,eq⟩
      simp only [hit,dispatch,service,reveal,↓reduceIte] at eq ⊢
      exact ⟨Nat.zero_le _,eq⟩
  apply stage_ask env (stage_room env (round_room env round)) (List.getElem?_eq_some_iff.mp round).choose
  refine ⟨fun u => (out u).index,?_,first,ready.1,
    columns_same (p := publicAt row) (m := out) (fun u => (exactMove u).2)
      (select_columns ready.2 ?_ ?_ ?_ ?_)⟩
  · exact fun u active => ⟨(exactMove u).1,((exactMove u).2.2.resolve_left active).1⟩
  · intro u hu
    simp only [Function.comp_apply] at hu
    cases h : presentAt i (row u) with
    | none => simp only [out,h,combine,idle]
    | some => simp [h] at hu
  · rintro t no rev u ⟨yes,tag⟩
    simp only [Function.comp_apply] at yes tag
    unfold out
    rw [found_past yes,combine,tag,ite_eq_right no,ite_eq_right rev]
    rfl
  · rintro u ⟨yes,tag⟩
    simp only [Function.comp_apply] at yes tag ⊢
    unfold out
    rw [found_past yes,combine,Option.getD_some,tag]
    exact ⟨rfl,rfl⟩
  obtain ⟨j,chosen⟩ := uniform
  intro f hf
  refine ⟨j,fun _ u v hu hv => control_ext hf ?_⟩
  exact (combine_eq (m := m) hu.1.2).trans
    ((chosen u v hu.1.2 hv.1.2 (hu.2.trans hv.2.symm)).trans (combine_eq (m := m) hv.1.2).symm)

private theorem service_at (u : A) (tag : AtControl (presentAt i ∘ row) r 5 u) :
    let c := serviceContext row i r u
    dispatch plan (publicAt row u) z.1 a.val i r (presentAt i (row u)) =
      (ServiceRun.advance plan c.1 (ServiceRun.indices c.1) c.2.1.1
        (ServiceRun.chunk z.1 c.2.1.1) c.2.2 c.2.1.2).2 := by
  obtain ⟨yes,tag⟩ := tag
  simp only [Function.comp_apply] at yes tag
  dsimp only [serviceContext]
  rw [found_past yes,dispatch,ite_eq_left tag,ServiceRun.askAt,ServiceRun.current_answer]
  simp only [Option.getD_some]

public theorem service_ask (env : Conditional.Environment d plan en q)
    (round : a.val[i]? = some r) (ready : Stage row i r first)
    (uniform : ServiceClasses row i r first) : Asked row i (stageBill q.endpoint r) := by
  let m := fun u => clipped q (dispatch plan (publicAt row u) z.1 a.val i r (presentAt i (row u)))
  apply class_ask env round ready m
  · intro u
    have ok := ServiceRun.clipped_same (q := q) (directory_length env.cost (row u).property.1)
      (stage_dispatch env (row u) round)
      (Online.question_size env (List.getElem?_eq_some_iff.mp round).choose (row u))
    exact ⟨ok.1.2.1,ok.2⟩
  obtain ⟨j,hj⟩ := uniform
  refine ⟨j,fun u v hu hv eq => ?_⟩
  unfold m
  rw [service_at u hu,service_at v hv,hj u v hu hv eq]

/-- The live wire functions include the full public tape. If only two such functions
occur among the service visits, one original wire separates them. -/
public theorem two_service_tapes (env : Conditional.Environment d plan en q)
    (round : a.val[i]? = some r) (ready : Stage row i r first)
    (few : ∀ u v w, AtControl (presentAt i ∘ row) r 5 u →
      AtControl (presentAt i ∘ row) r 5 v → AtControl (presentAt i ∘ row) r 5 w →
      wire (live i (row u)) = wire (live i (row v)) ∨
      wire (live i (row u)) = wire (live i (row w)) ∨
      wire (live i (row v)) = wire (live i (row w))) :
    Asked row i (stageBill q.endpoint r) := by
  apply class_ask env round ready (needed i ∘ row)
  · intro u
    have ok := Online.question_size env (List.getElem?_eq_some_iff.mp round).choose (row u)
    exact ⟨ok.2.1,Source.Same.refl _ _⟩
  let service := AtControl (presentAt i ∘ row) r 5
  let stream := fun u => wire (live i (row u))
  have one : ∃ j, ∀ u v, service u → service v → stream u j = stream v j →
      stream u = stream v := by
    by_cases separate : ∃ u v, service u ∧ service v ∧ stream u ≠ stream v
    · obtain ⟨u,v,hu,hv,diff⟩ := separate
      obtain ⟨j,ne⟩ := Classical.not_forall.mp
        (show ¬ ∀ j, stream u j = stream v j from fun same => diff (funext same))
      have pair (w : A) (hw : service w) : stream u = stream w ∨ stream v = stream w :=
        (few u v w hu hv hw).resolve_left diff
      refine ⟨j,?_⟩
      intro x y hx hy same
      rcases pair x hx with h | h <;> rcases pair y hy with k | k
      · exact h.symm.trans k
      · rw [← h,← k] at same
        exact (ne same).elim
      · rw [← h,← k] at same
        exact (ne same.symm).elim
      · exact h.symm.trans k
    exact ⟨0,fun u v hu hv _ => Classical.byContradiction (fun h => separate ⟨u,v,hu,hv,h⟩)⟩
  obtain ⟨j,ok⟩ := one
  refine ⟨first.length + (j+2),?_⟩
  intro u v hu hv eq
  have old (x : A) : wire (gates (live i (row x)) first) (first.length + (j+2)) = stream x j :=
    wire_after (false :: true :: live i (row x)) first (j+2)
  rw [old,old] at eq
  exact congrArg (policy d plan a z i) (ok u v hu hv eq)

public theorem two_service_ask (env : Conditional.Environment d plan en q)
    (round : a.val[i]? = some r) (ready : Stage row i r first)
    (few : ∀ u v w, AtControl (presentAt i ∘ row) r 5 u →
      AtControl (presentAt i ∘ row) r 5 v → AtControl (presentAt i ∘ row) r 5 w →
      u = v ∨ u = w ∨ v = w) :
    Asked row i (stageBill q.endpoint r) := by
  apply two_service_tapes env round ready
  intro u v w hu hv hw
  rcases few u v w hu hv hw with rfl | rfl | rfl <;> simp

end TlsAuthentication.Foundations.Signatures.Order.Observed
