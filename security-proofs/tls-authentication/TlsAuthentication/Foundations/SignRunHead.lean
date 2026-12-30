module

public import TlsAuthentication.Foundations.SignRunDispatch
public import TlsAuthentication.Foundations.SignObsCompile
import all TlsAuthentication.Targets.Game
import all Spec
import all TlsAuthentication.Foundations.SignBitsLogic
import all TlsAuthentication.Foundations.SignBitsFields
import all TlsAuthentication.Foundations.SignBitsProgram
import all TlsAuthentication.Foundations.SignBitsControl
import all TlsAuthentication.Foundations.SignObsFields
import all TlsAuthentication.Foundations.SignObsShape
import all TlsAuthentication.Foundations.SignSourceAlias

/-!
# Computing signing instructions from the service interpreter

The actual signing reduction may choose any directory alias. Per-bit
decision trees for the deterministic replay suffice, even if their
index wires differ from the canonical ones. Only an active signer
has to supply the digest length flag and digest bits.
-/

namespace TlsAuthentication.Foundations.Signatures.Order.ServiceRun
open Targets Circuit Composition Experiment Spec.TlsConn Source Online BitsTest Observed

variable {Ω S : Type} {d : Deployment Ω S} {a : d.Attacker} {ω : Ω} {x : Observation}
  {i : Nat} {f : Frame S} {r : Round} {plan : ServicePlan S}
  {q : Resources} {en : Enrollment Ω} {z : Advice d}

variable {A : Type} {src : A → Bits} {depth base : Nat}

private theorem reuse {value value' : A → Bool} {checks checks' : A → Prop}
    (h : BitsTest.Reads src value depth checks)
    (same : ∀ u, checks' u → checks u ∧ value u = value' u) :
    BitsTest.Reads src value' depth checks' := by
  induction depth generalizing checks checks' with
  | zero =>
    intro u v hu hv
    exact (same u hu).2.symm.trans ((h u v (same u hu).1 (same v hv).1).trans (same v hv).2)
  | succ k ih =>
    obtain ⟨i,read⟩ := h
    refine ⟨i,fun b => ih (read b) ?_⟩
    intro u yes
    exact ⟨⟨(same u yes.1).1,yes.2⟩,(same u yes.1).2⟩

public theorem transfer {p : A → PublicInput} {m n : A → Oracle.Move} {idx : A → Nat}
    (agree : ∀ u, Same (p u) (m u) (n u))
    (easy : Testable depth base src (columns q m idx)) :
    Testable depth base src (columns q n idx) := by
  obtain ⟨code,len,read⟩ := easy
  refine ⟨code,len,?_⟩
  have tags : (fun u => (m u).tag) = (fun u => (n u).tag) :=
    funext fun u => (agree u).1
  have left (u : A) (used : UsesBody (n u)) :
      UsesBody (m u) ∧ (m u).left = (n u).left := by
    exact ⟨by rwa [UsesBody,(agree u).1],
      (((agree u).2.resolve_left used.1).2.resolve_left used.2)⟩
  unfold columns at read ⊢
  rw [tags] at read
  intro bit mem
  rcases List.mem_append.mp mem with fixed | body
  · rcases List.mem_append.mp fixed with tag | index
    · exact read _ (List.mem_append_left _ (List.mem_append_left _ tag))
    obtain ⟨digit,member,rfl⟩ := List.mem_map.mp index
    refine reuse (read _ (List.mem_append_left _
      (List.mem_append_right _ (List.mem_map.mpr ⟨digit,member,rfl⟩)))) ?_
    intro u yes
    exact ⟨⟨fun eq => yes.1 ((agree u).1.symm.trans eq),yes.2⟩,rfl⟩
  obtain ⟨digit,member,rfl⟩ := List.mem_map.mp body
  have pick {b} (yes : b ∈ wide m :: digest m) :=
    read _ (List.mem_append_right _ (List.mem_map.mpr ⟨b,yes,rfl⟩))
  rcases List.mem_cons.mp member with rfl | digestBit
  · refine reuse (pick List.mem_cons_self) ?_
    intro u yes
    exact ⟨⟨(left u yes.1).1,trivial⟩,by simp only [restrict,wide,(left u yes.1).2]⟩
  obtain ⟨j,jmem,entry⟩ := List.mem_flatMap.mp digestBit
  obtain ⟨b,bmem,rfl⟩ := List.mem_map.mp entry
  refine reuse (pick (List.mem_cons_of_mem _ (List.mem_flatMap.mpr
    ⟨j,jmem,List.mem_map.mpr ⟨b,bmem,rfl⟩⟩))) ?_
  intro u yes
  obtain ⟨on,eq⟩ := left u yes.1
  refine ⟨⟨on,?_⟩,?_⟩
  · simp only [BitsTest.octet,eq]
    exact yes.2
  simp only [restrict,BitsTest.octet,eq]

public theorem observed_head {row : A → Supported d plan q a z} {moves : A → Oracle.Move}
    (agree : ∀ u, Compact q (moves u) ∧ Same (publicAt row u) (moves u) (needed i (row u)))
    (easy : Testable depth base (live i ∘ row) (columns q moves (fun u => (moves u).index))) :
    Head row i depth base := by
  refine ⟨fun u => (moves u).index,?_,transfer (n := needed i ∘ row)
    (fun u => (agree u).2) easy⟩
  intro u notIdle
  exact ⟨(agree u).1.2.1,((agree u).2.2.resolve_left notIdle).1⟩

/-- Concrete observable inputs for any family of supported executions.
No canonical directory choice occurs in these columns. -/
@[expose] public def replayColumns (q : Resources) (plan : ServicePlan S) (program : Program)
    (r : Round) (i : Nat) (tape : Bytes) (pub : A → PublicInput) (past : A → Option Bits) :=
  let moves := fun u => clipped q (dispatch plan (pub u) tape program i r (past u))
  columns q moves (fun u => (moves u).index)

public theorem replay_head (env : Conditional.Environment d plan en q)
    {row : A → Supported d plan q a z} {obs : A → Observation}
    (done : ∀ u, execute (spec d.address) (d.game.sample a (row u).val).input = .done (obs u))
    (round : a.val[i]? = some r)
    (easy : Testable depth base (live i ∘ row)
      (replayColumns q plan a.val r i z.1 (publicAt row) fun u =>
        (positions d a (row u).val (obs u))[i]?.map Frame.past)) :
    Head row i depth base :=
  observed_head (moves := fun u => clipped q (dispatch plan (publicAt row u) z.1 a.val i r
    ((positions d a (row u).val (obs u))[i]?.map Frame.past)))
    (fun u => bounded_dispatch env (row u) (done u) round) easy

/-- Compile one charged signing instruction once the bounded decision
trees have been constructed on the signing-game input. -/
public theorem replay_ask (env : Conditional.Environment d plan en q)
    {row : A → Supported d plan q a z} {obs : A → Observation}
    (done : ∀ u, execute (spec d.address) (d.game.sample a (row u).val).input = .done (obs u))
    (round : a.val[i]? = some r) (cap : Funded d.limits q depth base)
    (easy : Testable depth base (live i ∘ row)
      (replayColumns q plan a.val r i z.1 (publicAt row) fun u =>
        (positions d a (row u).val (obs u))[i]?.map Frame.past)) :
    Asked row i (askBill q.endpoint depth base) :=
  Observed.ask env cap (List.getElem?_eq_some_iff.mp round).choose
    (replay_head env done round easy)

end TlsAuthentication.Foundations.Signatures.Order.ServiceRun
