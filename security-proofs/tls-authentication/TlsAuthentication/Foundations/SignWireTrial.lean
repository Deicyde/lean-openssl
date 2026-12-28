module

public import TlsAuthentication.Foundations.SignWireRead
public import TlsAuthentication.Foundations.SignExact
import all TlsAuthentication.Foundations.CaExactWires

/-!
# Reusing any two eligible rounds as a zero-query signature player

An empty preceding reply tape works at every public encoding length.
For a nonempty fixed suffix the chosen public boundary must agree with
the actual one. The two rounds need not have the same reply suffixes.
-/

namespace TlsAuthentication.Foundations.Signatures.Order.Registers
open Targets Circuit Authority Authority.Lookup Authority.Exact Composition Experiment

public structure Source (l : Limits) (q : Resources) where
  round : Round
  fields : Outputs q
  width : Nat
  replies : Bits
  price : round.size ≤ l.work

public structure Trial (l : Limits) (q : Resources) where
  left : Source l q
  right : Source l q

variable {l : Limits} {q : Resources} {Ω S : Type} {d : Deployment Ω S}
  {plan : ServicePlan S} {en : Enrollment Ω} {a : d.Attacker}

@[expose] public def network (a : d.Attacker) (r : Round) (member : r ∈ a.val)
    (o : Outputs q) (width : Nat) (replies : Bits) : Source d.limits q :=
  ⟨r,o,width,replies,Nat.le_trans (Exact.round_le member) a.property.2⟩

@[expose] public def Source.boundary (s : Source l q) : Nat :=
  if s.replies = [] then q.endpoint else min s.width q.endpoint

@[expose] public def Source.pins (s : Source l q) : List Nat :=
  historyPins s.boundary s.replies

@[expose] public def Source.Aligned (s : Source l q) (pub : Bits) : Prop :=
  s.replies = [] ∨ pub.length = s.width

private theorem Source.le (s : Source l q) : s.boundary ≤ q.endpoint := by
  unfold boundary
  split
  · exact Nat.le_refl _
  exact Nat.min_le_right _ _

private theorem empty_agrees {pub : Bits} {n : Nat} (le : pub.length ≤ n) :
    ReplayInput.Same (Exact.tape (historyPins n []) pub) pub := by
  intro i
  simp only [Exact.tape,historyPins,List.map_nil,List.append_nil,List.map_map]
  by_cases hi : i < n
  · rw [wire,List.getElem?_map,List.getElem?_range hi,Option.map_some]
    rfl
  rw [wire,wire,List.getElem?_eq_none (by rw [List.length_map,List.length_range]; omega),
    List.getElem?_eq_none (by omega)]

private theorem same_run {u v : Bits} (same : ReplayInput.Same u v) (code : Code) :
    ReplayInput.Same (Lookup.run u code) (Lookup.run v code) := by
  induction code generalizing u v with
  | nil => exact same
  | cons g gs ih =>
    rw [Exact.step,Exact.step,same g.1,same g.2]
    apply ih
    intro j
    cases j with
    | zero => rfl
    | succ j => exact same j

private theorem Source.agrees (s : Source l q) {pub : Bits} (size : pub.length ≤ q.endpoint)
    (ok : s.Aligned pub) :
    ReplayInput.Same (gates (Exact.tape s.pins pub) s.round.code)
      (gates (pub ++ s.replies) s.round.code) := by
  have eq : ReplayInput.Same (Exact.tape s.pins pub) (pub ++ s.replies) := by
    unfold pins boundary
    split
    · rename_i empty
      rw [empty,List.append_nil]
      exact empty_agrees size
    rename_i someReplies
    have width := ok.resolve_left someReplies
    rw [← width,Nat.min_eq_left size]
    have h := history_read pub [] s.replies
    rw [List.append_nil] at h
    rw [h]
    exact fun _ => rfl
  apply same_run
  intro j
  match j with
  | 0 | 1 => rfl
  | j+2 => exact eq j

private theorem same_nat {u v : Bits} (same : ReplayInput.Same u v) (is : List Nat) :
    readNat u is = readNat v is := by
  induction is with
  | nil => rfl
  | cons j js ih =>
    simp only [readNat,List.foldr_cons] at ih ⊢
    rw [ih,same j]

private theorem same_payload {u v : Bits} (same : ReplayInput.Same u v) (r : Round) :
    Oracle.payload u r = Oracle.payload v r := by
  simp only [Oracle.payload,same_nat same]

@[expose] public def Trial.player (t : Trial l q) : Oracle.Player :=
  Registers.player t.left.round t.right.round t.left.fields t.right.fields t.left.pins t.right.pins

@[expose] public def Trial.move (t : Trial l q) (pub : Bits) : Oracle.Move :=
  output t.left.round t.right.round t.left.fields t.right.fields
    (pub ++ t.left.replies) (pub ++ t.right.replies)

public theorem Trial.eligible (t : Trial d.limits q) (cost : Adequate d plan en q) :
    Oracle.Eligible (q.limits d.limits.rounds) t.player :=
  Registers.eligible cost t.left.price t.right.price _ _ t.left.le t.right.le _ _

public theorem Trial.read (t : Trial l q) {pub : Bits} (size : pub.length ≤ q.endpoint)
    (left : t.left.Aligned pub) (right : t.right.Aligned pub) :
    Oracle.eval t.player.final pub = t.move pub := by
  have x := t.left.agrees size left
  have y := t.right.agrees size right
  rw [Trial.player,compiled_output,Trial.move]
  simp only [output,same_nat x,same_payload x,same_payload y]

public theorem Trial.run (t : Trial l q) {pub : Bits} (size : pub.length ≤ q.endpoint)
    (left : t.left.Aligned pub) (right : t.right.Aligned pub)
    {X : Type} (step : X → Oracle.Move → X × Bits) (s : X) :
    Oracle.run t.player pub step s = (s,t.move pub) :=
  congrArg (Prod.mk s) (t.read size left right)

end TlsAuthentication.Foundations.Signatures.Order.Registers
