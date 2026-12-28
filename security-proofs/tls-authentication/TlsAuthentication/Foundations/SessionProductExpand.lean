module

public import TlsAuthentication.Foundations.SessionProductChannel
import all TlsAuthentication.Foundations.Channel
import all TlsAuthentication.Foundations.Oracle
import all tls.KeySchedule

/-!
# Matching the actual adaptive expansion table to reserve intervals

A new request consumes either key and IV or key, IV and Finished bytes.
A cache hit consumes nothing. Induction over the actual Oracle.run query
list gives an interval for every stored answer, including repeated
requests. The interval identifies the bytes. It does not allow a game
player to select a challenge after observing a sample.
-/

namespace TlsAuthentication.Foundations.Origins.SessionProduct
open Targets Composition Spec.Tls13

variable {Ω : Type} (s : Suite) (x : Draw Ω)

public abbrev Entry := (Nat × Bytes) × Bytes

@[expose] public def responseWidth (role : Nat) :=
  keyWidth s + (if role < 2 then s.hash.L else 0)

@[expose] public def spent (rows : List Entry) :=
  (rows.map fun row => responseWidth s row.1.1).sum

@[expose] public def start (rows : List Entry) := s.hash.L + spent s rows

@[expose] public def located (row : Entry) : Prop :=
  ∃ offset, offset + blockWidth s ≤ scheduleWidth s ∧
    row.2 = slice offset (keyWidth s) x ++
      (if row.1.1 < 2 then slice (offset + keyWidth s) s.hash.L x else [])

public structure Aligned (st : Channel.Expansion) : Prop where
  rest : st.coins = (slice 0 (scheduleWidth s) x).drop (start s st.used)
  answers : ∀ row ∈ st.used, located s x row

private theorem bytes_le (rows : List Entry) : spent s rows ≤ rows.length * blockWidth s := by
  induction rows with
  | nil => simp [spent]
  | cons y ys ih =>
    rw [List.length_cons, Nat.succ_mul, Nat.add_comm]
    have bound : responseWidth s y.1.1 ≤ blockWidth s := by
      unfold responseWidth blockWidth
      split <;> omega
    exact Nat.add_le_add bound ih

private theorem space {rows : List Entry} (h : rows.length < 16) :
    start s rows + blockWidth s ≤ scheduleWidth s := by
  have bound := Nat.mul_le_mul_right (blockWidth s) (show rows.length + 1 ≤ 16 from h)
  rw [Nat.succ_mul] at bound
  unfold start scheduleWidth
  rw [Nat.add_assoc]
  exact Nat.add_le_add_left (Nat.le_trans (Nat.add_le_add_right (bytes_le s rows) _) bound) _

private theorem segment {offset width : Nat} (fit : offset + width ≤ scheduleWidth s) :
    ((slice 0 (scheduleWidth s) x).drop offset).take width = slice offset width x := by
  simp only [slice, List.drop_zero, List.drop_take, List.take_take, Nat.min_eq_left (by omega :
    width ≤ scheduleWidth s - offset)]

private theorem fresh {st : Channel.Expansion} (ok : Aligned s x st)
    (small : st.used.length < 16) (role : Nat) (hash : Bytes) :
    located s x ((role, hash), st.coins.take (responseWidth s role)) := by
  have room := space s small
  refine ⟨start s st.used, room, ?_⟩
  simp only [ok.rest, responseWidth]
  split
  · unfold blockWidth at room
    rw [segment s x room]
    unfold slice
    rw [List.take_add, List.drop_drop]
  · rw [Nat.add_zero, List.append_nil]
    exact segment s x (Nat.le_trans (Nat.add_le_add_left (Nat.le_add_right _ _) _) room)

public theorem expand_step {st : Channel.Expansion} (key : s.hash.Digest)
    (m : Oracle.Move) (ok : Aligned s x st) (small : st.used.length < 16) :
    let next := (Channel.expandStep s key true st m).1
    Aligned s x next ∧ next.used.length ≤ st.used.length + 1 := by
  unfold Channel.expandStep
  dsimp only
  split
  · exact ⟨ok, Nat.le_succ _⟩
  · refine ⟨⟨?_, ?_⟩, Nat.le_refl _⟩
    · simp only [ok.rest, List.drop_drop, start, spent, List.map_cons, List.sum_cons]
      rw [Nat.add_assoc, Nat.add_comm ((st.used.map _).sum)]
      rfl
    · intro row member
      rcases List.mem_cons.mp member with rfl | h
      · exact fresh s x ok small _ _
      · exact ok.answers row h

private theorem query_list (key : s.hash.Digest) (qs : List Oracle.Instruction)
    (st : Channel.Expansion) (past : Circuit.Bits) (ok : Aligned s x st)
    (small : st.used.length + qs.length ≤ 16) :
    Aligned s x (qs.foldl (fun (state, bits) u =>
      let (next, reply) := Channel.expandStep s key true state (Oracle.eval u bits)
      (next, bits ++ reply)) (st, past)).1 := by
  induction qs generalizing st past with
  | nil => exact ok
  | cons u qs ih =>
    rw [List.length_cons] at small
    obtain ⟨next, bound⟩ := expand_step s x key (Oracle.eval u past) ok (by omega)
    rw [List.foldl_cons]
    exact ih (Channel.expandStep s key true st (Oracle.eval u past)).1
      (past ++ (Channel.expandStep s key true st (Oracle.eval u past)).2) next (by omega)

/-- Every stored ideal answer in an eligible expansion run has an
actual record key and IV interval in the shared reserve, followed by
the exact Finished interval for handshake roles. -/
public theorem expansion_table {q : Resources} (p : EligiblePlayer (q.limits 16))
    (key : s.hash.Digest) :
    let coins := slice 0 (scheduleWidth s) x
    let result := Oracle.run p.val [] (Channel.expandStep s key true)
      { coins := coins.drop s.hash.L }
    Aligned s x result.1 := by
  have depth : p.val.queries.length ≤ 16 := p.property.1
  exact query_list s x key p.val.queries { coins := (slice 0 (scheduleWidth s) x).drop s.hash.L }
    [] ⟨rfl, by simp⟩ (by simpa using depth)

/-- A positive test of the concrete ideal schedule has exactly this
digest and a table satisfying the interval invariant. -/
public theorem ideal_schedule {base : Law Ω} {q : Resources} {n : Nat}
    (fit : scheduleWidth s ≤ n) (choose : Compiler Ω (q.limits 16))
    (hit : (scheduleChallenge base q n s fit choose).event
      (fun p => Channel.expandGuess s p true) x) :
    ∃ key : s.hash.Digest, key.toList = slice 0 s.hash.L x ∧
      let p := choose (outside 0 (scheduleWidth s) x)
      let result := Oracle.run p.val [] (Channel.expandStep s key true)
        { coins := (slice 0 (scheduleWidth s) x).drop s.hash.L }
      Oracle.guess result.2 ∧ Aligned s x result.1 := by
  let p := choose (outside 0 (scheduleWidth s) x)
  change Channel.expandGuess s p.val true (slice 0 (scheduleWidth s) x) at hit
  unfold Channel.expandGuess at hit
  split at hit
  · exact hit.elim
  · rename_i key eq
    refine ⟨key, ?_, hit, expansion_table s x p key⟩
    unfold Channel.fixed at eq
    split at eq
    · cases eq
      rw [Vector.toList_mk, List.toList_toArray]
      exact schedule_head base q n s fit choose x
    · contradiction

/-- Given a *fixed* interval witnessing a row, the original ideal
expansion bytes are exactly these preselected terminal tapes. -/
public theorem expansion_terminal {base : Law Ω} {q : Resources} {n : Nat}
    (offer : Channel.Offered s) (offset : Nat) (fit : offset + blockWidth s ≤ n)
    (privacy integrity : Compiler Ω q.records) (finish : Compiler Ω (q.limits 1))
    (row : Entry)
    (atOffset : row.2 = slice offset (keyWidth s) x ++
      (if row.1.1 < 2 then slice (offset + keyWidth s) s.hash.L x else [])) :
    let t := terminal base q n s offer offset fit privacy integrity finish
    row.2 = t.integrity.tape x ++ (if row.1.1 < 2 then t.finish.tape x else []) :=
  atOffset

end TlsAuthentication.Foundations.Origins.SessionProduct
