module

public import TlsAuthentication.Foundations.SignLinearPrice

/-!
# Applying the shared graph to actual accepting executions

A family uses the unchanged signing cell. Only widths must be shared
across runs. In particular the first non-passive command may disclose
different directory entries on different samples.
-/

namespace TlsAuthentication.Foundations.Signatures.Order.Linear
open Targets Targets.Recorder Circuit Composition Experiment Spec.TlsConn Source

variable {S Ω : Type} {d : Deployment Ω S} {plan : ServicePlan S} {en : Enrollment Ω}
  {q : Resources} {a : d.Attacker} {z : Advice d} {width i j : Nat} {r s : Round}

public abbrev RowAt (d : Deployment Ω S) (plan : ServicePlan S) (q : Resources)
    (a : d.Attacker) (z : Advice d) := {u : Ω × Observation //
      d.law.support u.1 ∧ Cell d plan (instrument Recorder.actual) q a z u.1 ∧
        execute (spec d.address) (d.game.sample a u.1).input = .done u.2}

@[expose] public def location (u : RowAt d plan q a z) :=
  positions d a u.val.1 u.val.2

@[expose] public def startBits (u : RowAt d plan q a z) :=
  initialBits (d.publicInput u.val.1)

public structure Family (d : Deployment Ω S) (plan : ServicePlan S) (q : Resources)
    (a : d.Attacker) (z : Advice d) (i : Nat) (r : Round) (width : Nat) : Prop where
  span : ∀ u : RowAt d plan q a z, (startBits u).length = width
  visited : ∀ u : RowAt d plan q a z, ∃ f, (location u)[i]? = some f ∧
    Passive.Prefix a.val (location u) i ∧ control r f.past ≠ 5
  widths : ∀ j, j < i → ∃ n, ∀ u : RowAt d plan q a z, ∀ s f,
    a.val[j]? = some s → (location u)[j]? = some f → (Passive.response s f.past).length = n

public theorem Family.earlier (h : Family d plan q a z i r width) (lt : j < i)
    (pos : a.val[j]? = some s) (u : RowAt d plan q a z) :
    ∃ f, (location u)[j]? = some f ∧ Passive.Prefix a.val (location u) j ∧
      (2 ≤ control s f.past ∧ control s f.past < 5) := by
  obtain ⟨_,here,before,_⟩ := h.visited u
  have top := (List.getElem?_eq_some_iff.mp here).choose
  have found := List.getElem?_eq_getElem (Nat.lt_trans lt top)
  exact ⟨_,found,fun k hk => before k (Nat.lt_trans hk lt),before _ lt _ _ pos found⟩

public theorem Family.uniform (h : Family d plan q a z i r width)
    (env : Conditional.Environment d plan en q) :
    Uniform (a.val.take i) (fun u : RowAt d plan q a z => startBits u) := by
  intro j s mem
  obtain ⟨hj,eq⟩ := List.getElem?_eq_some_iff.mp mem
  rw [List.getElem_take] at eq
  rw [List.length_take] at hj
  have lt : j < i := by omega
  have orig : a.val[j]? = some s :=
    (List.getElem?_eq_getElem (by omega)).trans (congrArg some eq)
  obtain ⟨n,shape⟩ := h.widths _ lt
  refine ⟨n,?_⟩
  intro u
  obtain ⟨f,position,pass,bound⟩ := h.earlier lt orig u
  obtain ⟨hw,hit,done⟩ := u.property
  have same := (Passive.prior env hw hit done position orig pass).1
  dsimp only [startBits]
  rw [List.take_take,Nat.min_eq_left (by omega),← same]
  exact ⟨bound,shape u _ _ orig position⟩

public theorem Family.quiet (h : Family d plan q a z i r width)
    (env : Conditional.Environment d plan en q) (lt : j < i)
    (pos : a.val[j]? = some s) (u : RowAt d plan q a z) :
    atRound d plan a z u.val.1 u.val.2 j = Order.idle := by
  obtain ⟨f,position,_,lo,hi⟩ := h.earlier lt pos u
  obtain ⟨hw,hit,done⟩ := u.property
  obtain ⟨_,step,_⟩ := Source.actual env hw hit done pos position
  generalize eq : atRound d plan a z u.val.1 u.val.2 j = n at step ⊢
  cases step with
  | client _ => rfl
  | server t => omega
  | reveal g active found => omega

public theorem Family.realize (h : Family d plan q a z i r width)
    (env : Conditional.Environment d plan en q) (round : a.val[i]? = some r) :
    ∃ op : Oracle.Instruction,
      op.first.code.length ≤ gatesNeeded (a.val.take i) r + 1 ∧
      op.size ≤ charge q width (a.val.take i) r ∧ ∀ u : RowAt d plan q a z,
        Same (d.publicInput u.val.1) (Oracle.eval op (feed d plan a u.val.1 u.val.2 i))
          (atRound d plan a z u.val.1 u.val.2 i) := by
  let live := fun u : RowAt d plan q a z => feed d plan a u.val.1 u.val.2 i
  have init : ∀ u, ∃ suffix, live u = startBits u ++ suffix := fun _ => ⟨_,rfl⟩
  obtain ⟨op,len,paid,ok⟩ := produce q _ r h.span init (h.uniform env)
  refine ⟨op,len,paid,?_⟩
  intro u
  obtain ⟨f,pos,before,notServer⟩ := h.visited u
  obtain ⟨hw,hit,done⟩ := u.property
  have history := (Passive.prior env hw hit done pos round before).1
  obtain ⟨tag,idx⟩ := ok u
  change f.past = Passive.compute (a.val.take i) (startBits u) at history
  rw [← history] at tag idx
  obtain ⟨reply,dispatch,_⟩ := Source.actual env hw hit done round pos
  generalize eq : atRound d plan a z u.val.1 u.val.2 i = n at dispatch ⊢
  cases dispatch with
  | client small =>
    rw [ite_eq_right (by omega)] at tag
    exact Same.idle (tag (by omega))
  | server t => contradiction
  | reveal g active found =>
    have limit := directory_length env.cost hw
    have below := (List.getElem?_eq_some_iff.mp found).choose
    rw [ite_eq_left active] at tag
    exact disclose_same (secret := d.server.credential (d.initial u.val.1) g.key) found
      (tag (by omega)) (idx (by omega))

end TlsAuthentication.Foundations.Signatures.Order.Linear
