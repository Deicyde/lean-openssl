module

public import TlsAuthentication.Foundations.CaSourceAssemble
import all TlsAuthentication.Foundations.CaSynthesisJoin
import all TlsAuthentication.Foundations.CaPacketTrial
import all TlsAuthentication.Foundations.CaExactWires
import all TlsAuthentication.Foundations.CopyMove

/-! # Reading one TLS field across network round boundaries -/

namespace TlsAuthentication.Foundations.Authority.Packet.Fragments
open Targets Circuit Lookup Extract Exact Columns Spec.TlsConn

variable {Ω S : Type} {d : Deployment Ω S} {plan : ServicePlan S} {en : Enrollment Ω}
  {q : Resources} {l : Limits}

/-- The windows are in chronological order. The last round supplies the
offset. No byte of a field needs to be wholly inside any one round. -/
public structure Schedule (l : Limits) where
  earlier : List (Trial l)
  last : Trial l
  cost : Circuit.Eligible l ((earlier ++ [last]).map Trial.round)

@[expose] public def chunk (input : Bits) (t : Trial l) : Bytes :=
  t.window.map (Replay.byte (gates (tape t.layout input) t.round.code))

@[expose] public def Schedule.body (s : Schedule l) (input : Bits) : Bytes :=
  (s.earlier ++ [s.last]).flatMap (chunk input)

@[expose] public def Schedule.index (s : Schedule l) (input : Bits) :=
  readNat (gates (tape s.last.layout input) s.last.round.code) s.last.offset.toList

@[expose] public def Schedule.field (s : Schedule l) (input : Bits) :=
  candidateAt ((s.body input).take 16384) (s.index input)

@[expose] public def Schedule.program (s : Schedule l) (q : Resources) :=
  player q s.earlier.reverse s.last

private theorem subcost {xs ys : Program} (h : List.Sublist xs ys) : Circuit.size xs ≤ Circuit.size ys := by
  induction h with
  | slnil => exact Nat.le_refl _
  | cons _ _ ih => exact Nat.le_trans ih (Nat.le_add_left _ _)
  | cons_cons _ _ ih => exact Nat.add_le_add_left ih _

public theorem from_attacker {a : d.Attacker} {xs : List (Trial d.limits)}
    (sub : List.Sublist (xs.map Trial.round) a.val) : Circuit.Eligible d.limits (xs.map Trial.round) :=
  ⟨Nat.le_trans sub.length_le a.property.1,Nat.le_trans (subcost sub) a.property.2⟩

public theorem Schedule.eligible (s : Schedule d.limits) (cost : Adequate d plan en q) :
    Oracle.Eligible (q.limits 0) (s.program q) := by
  apply Fragments.eligible cost
  obtain ⟨count,size⟩ := s.cost
  unfold Circuit.Eligible
  simp only [Circuit.size,List.map_reverse,List.map_append,List.map_cons,List.map_nil,
    List.sum_append,List.sum_reverse,List.sum_cons,List.sum_nil,List.length_map,
    List.length_append,List.length_reverse,List.length_cons,List.length_nil] at count size ⊢
  exact ⟨by omega,by omega⟩

private theorem read_all (ts : List (Trial l)) (q : Resources) (input : Bits)
    (fits : input.length ≤ q.endpoint) :
    (assemble q ts).bytes input = ts.reverse.flatMap (chunk input) := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    rw [assemble,join_bytes,ih,List.reverse_cons,List.flatMap_append,List.flatMap_cons,
      List.flatMap_nil,List.append_nil,Trial.relocated,replay_bytes,t.visible q fits]
    rfl

private theorem selected (ts : List (Trial l)) (t : Trial l) (q : Resources) (input : Bits)
    (fits : input.length ≤ q.endpoint) :
    distance (assemble q (t::ts)) (selector q ts t) input =
      readNat (gates (tape t.layout input) t.round.code) t.offset.toList := by
  have eq := Packet.selector_eq t q input
  rw [t.visible q fits] at eq
  rw [← eq,distance,distance,selector,Vector.toList_map]
  apply Exact.read_eq
  intro i
  let x := false :: true :: input
  let left := (assemble q ts).code
  let right := (t.relocated q).code
  have len : right.length = t.round.code.length := length_relocate _ _ _
  change wire (Lookup.run x (left ++ Columns.shift left.length 0 right))
    (move left.length t.round.code.length i) = wire (Lookup.run x right) i
  rw [run_append,← len]
  have h := shifted_run left.length 0 right (Lookup.run x left) x
    (fun j => by rw [move,ite_eq_right (Nat.not_lt_zero _),wire_after]) i
  rw [Nat.zero_add] at h
  exact h

public theorem Schedule.run (s : Schedule l) (q : Resources) (input : Bits)
    (fits : input.length ≤ q.endpoint) (ok : s.field input ≠ []) :
    (Oracle.run (s.program q) input (fun _ _ => ((), [])) ()).2.left = s.field input := by
  have eq : candidateAt (((assemble q (s.last :: s.earlier.reverse)).bytes input).take 16384)
      (distance (assemble q (s.last :: s.earlier.reverse))
        (selector q s.earlier.reverse s.last) input) = s.field input := by
    rw [selected _ _ _ _ fits,read_all _ _ _ fits,List.reverse_cons,List.reverse_reverse]
    rfl
  exact (answer _ _ _ (by rw [eq]; exact ok)).trans eq

/-- A fixed offset is a special case. Later gates have pushed both
constant addresses back by the original round's code length. -/
@[expose] public def Schedule.atIndex (s : Schedule l) (j : Nat) : Schedule l :=
  { earlier := s.earlier
    last := {s.last with
      offset := (Oracle.CopyMove.literal 14 j).map (s.last.round.code.length + ·)}
    cost := by simpa only [List.map_append,List.map_cons,List.map_nil] using s.cost }

public theorem Schedule.fixed (s : Schedule l) {j : Nat} (hj : j < 16384) (input : Bits) :
    (s.atIndex j).field input = candidateAt ((s.body input).take 16384) j := by
  have idx : (s.atIndex j).index input = j := by
    change readNat (gates (tape s.last.layout input) s.last.round.code)
      ((Oracle.CopyMove.literal 14 j).map (s.last.round.code.length + ·)).toList = j
    rw [Vector.toList_map]
    have val := Oracle.CopyMove.read_literal (tape s.last.layout input)
      14 j (show j < 2^14 from hj)
    refine Eq.trans ?_ val
    apply Exact.read_eq
    intro i
    exact wire_after _ _ _
  rw [field,idx]
  simp only [body,List.flatMap_append,List.flatMap_cons,List.flatMap_nil,atIndex,chunk]

end TlsAuthentication.Foundations.Authority.Packet.Fragments
