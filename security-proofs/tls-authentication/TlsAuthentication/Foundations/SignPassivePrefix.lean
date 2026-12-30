module

public import TlsAuthentication.Foundations.SignPassiveTrace

/-!
# Arbitrarily many passive commands before the first connect

Each step appends an exact network API encoding computed from the
program and the current network tape. The signing oracle appends only
one false bit per command. The two offsets may differ.
-/

namespace TlsAuthentication.Foundations.Signatures.Order.Passive
open Targets Targets.Recorder Composition Experiment Spec.TlsConn Circuit Source

variable {S Ω : Type} {d : Deployment Ω S} {plan : ServicePlan S} {en : Enrollment Ω}
  {q : Resources} {a : d.Attacker} {ω : Ω} {x : Observation} {z : Advice d}
  {i : Nat} {r : Round} {f next : Frame S}

@[expose] public def compute : Program → Bits → Bits
  | [], past => past
  | u :: rs, past => compute rs (past ++ response u past)

public theorem append (rs : Program) (past : Bits) (u : Round) :
    compute (rs ++ [u]) past = compute rs past ++ response u (compute rs past) := by
  induction rs generalizing past with
  | nil => rfl
  | cons r rs ih => exact ih _

@[expose] public def Prefix (rs : Program) (fs : List (Frame S)) (i : Nat) : Prop :=
  ∀ j, j < i → ∀ u g, rs[j]? = some u → fs[j]? = some g →
    2 ≤ control u g.past ∧ control u g.past < 5

public theorem prior (env : Conditional.Environment d plan en q)
    (hw : d.law.support ω) (hit : Cell d plan (instrument Recorder.actual) q a z ω)
    (done : execute (spec d.address) (d.game.sample a ω).input = .done x)
    (pos : (positions d a ω x)[i]? = some f) (round : a.val[i]? = some r)
    (before : Prefix a.val (positions d a ω x) i) :
    f.past = compute (a.val.take i) (initialBits (d.publicInput ω)) ∧
    feed d plan a ω x i = initialBits (d.publicInput ω) ++ List.replicate i false := by
  induction i generalizing f r with
  | zero =>
    have eq := Option.some.inj (pos.symm.trans (first_position env hw hit done))
    rw [eq]
    simp only [List.take_zero,compute,feed,replies,List.flatMap_nil,List.replicate_zero]
    exact ⟨True.intro,True.intro⟩
  | succ j ih =>
    have hpos := (List.getElem?_eq_some_iff.mp pos).choose
    have hr := (List.getElem?_eq_some_iff.mp round).choose
    have atPrev := List.getElem?_eq_getElem (Nat.lt_of_succ_lt hpos)
    have atGate := List.getElem?_eq_getElem (Nat.lt_of_succ_lt hr)
    obtain ⟨lo,hi⟩ := before j (Nat.lt_succ_self _) _ _ atGate atPrev
    have clean : Before a.val (positions d a ω x) j := by
      intro k lt u g hu hg
      have b := (before k (by omega) u g hu hg).1
      omega
    have knownNow : known (Before a.val (positions d a ω x) j)
        (request a.val[j] (positions d a ω x)[j].past).call := by
      refine ⟨?_,.inl clean⟩
      let n := control a.val[j] (positions d a ω x)[j].past
      have choices : n = 2 ∨ n = 3 ∨ n = 4 := by change 2 ≤ n at lo; change n < 5 at hi; omega
      unfold request
      rcases choices with a2 | a3 | a4
      · simp [show control a.val[j] (positions d a ω x)[j].past = 2 from a2, Command.call]
      · simp [show control a.val[j] (positions d a ω x)[j].past = 3 from a3, Command.call]
      · simp [show control a.val[j] (positions d a ω x)[j].past = 4 from a4, Command.call]
    obtain ⟨later,_,more⟩ := step env hw hit done atGate atPrev pos hi knownNow
    obtain ⟨front,zeros⟩ := ih atPrev atGate (fun k lt => before k (by omega))
    rw [later,front,more,zeros,List.take_succ_eq_append_getElem (by omega),append,
      List.append_assoc,List.replicate_succ']
    exact ⟨rfl,rfl⟩

public theorem prior_length (env : Conditional.Environment d plan en q)
    (hw : d.law.support ω) (hit : Cell d plan (instrument Recorder.actual) q a z ω)
    (done : execute (spec d.address) (d.game.sample a ω).input = .done x)
    (pos : (positions d a ω x)[i]? = some f) (round : a.val[i]? = some r)
    (before : Prefix a.val (positions d a ω x) i) :
    (feed d plan a ω x i).length = (initialBits (d.publicInput ω)).length + i := by
  rw [(prior env hw hit done pos round before).2,List.length_append,List.length_replicate]

end TlsAuthentication.Foundations.Signatures.Order.Passive
