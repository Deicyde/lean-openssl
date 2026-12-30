module

public import TlsAuthentication.Foundations.SessionSealReserve
import all TlsAuthentication.Foundations.SessionUnion
import all TlsAuthentication.Foundations.Channel
import all tls.KeySchedule

/-!
# Integrity on the actual adaptive expansion table

The row may be selected after the last expansion, even on a cache hit.
The tests themselves must be fixed as functions of the complementary
draws for each potential position of the traffic key and IV.
-/

namespace TlsAuthentication.Foundations.Origins.SessionCut.Batch
open Targets Composition Spec.Tls13 Oracle Channel SessionProduct

variable {Ω S : Type} {d : Deployment Ω S} {plan : ServicePlan S}
  {en : Enrollment Ω} {q : Resources} {s : Suite} {n : Nat} {ε δ : Rat}

/-- The interval also accounts for the independently sampled Finished
bytes appended after the traffic key on both handshake roles. -/
@[expose] public def Family.row (f : Family Ω q) (s : Suite) (x : Draw Ω)
    (row : SessionProduct.Entry) : Prop :=
  ∃ i, i + blockWidth s ≤ scheduleWidth s ∧
    row.2 = slice i (keyWidth s) x ++
      (if row.1.1 < 2 then slice (i + keyWidth s) s.hash.L x else []) ∧
    f.atKey s i x (row.2.take (keyWidth s))

/-- The expansion program and even its input digest are quantified
inside the event. A fixed family is used across the entire union. -/
@[expose] public def Family.table (f : Family Ω q) (s : Suite) (x : Draw Ω) : Prop :=
  ∃ (p : EligiblePlayer (q.limits 16)) (key : s.hash.Digest),
    let init := (slice 0 (scheduleWidth s) x).drop s.hash.L
    let result := Oracle.run p.val [] (expandStep s key true) {coins := init}
    ∃ row ∈ result.1.used, f.row s x row

public theorem Family.table_bound (f : Family Ω q) (cost : Adequate d plan en q)
    (offer : Offered s) (record : RecordSecurity q.records ε)
    (fit : scheduleWidth s ≤ n) :
    (law d.law q n).probability (f.table s) ≤ 1520 * ε := by
  refine Rat.le_trans ?_ (f.bound cost offer record fit)
  apply Origins.event_le
  rintro x hx ⟨p,key,row,mem,i,room,eq,win⟩
  have pos : 0 < blockWidth s := by rcases offer with rfl | rfl | rfl <;> decide +kernel
  have cap := schedule_width s offer
  have low : i + keyWidth s ≤ n := by unfold blockWidth at room; omega
  have len : (slice i (keyWidth s) x).length = keyWidth s :=
    ((reserve_split d.law q n).interval i (keyWidth s) low).uniform.1 x hx
  rw [eq,List.take_left' len] at win
  exact ⟨i,by omega,room,win⟩

/-- Once the selector succeeds for the real position of some row,
the key and IV prefix of the stored response is sufficient. -/
public theorem Family.mark (f : Family Ω q) (s : Suite) (x : Draw Ω)
    (p : EligiblePlayer (q.limits 16)) (key : s.hash.Digest)
    (row : SessionProduct.Entry)
    (mem : row ∈ (Oracle.run p.val [] (expandStep s key true)
      {coins := (slice 0 (scheduleWidth s) x).drop s.hash.L}).1.used)
    (select : ∀ i, i + blockWidth s ≤ scheduleWidth s →
      row.2 = slice i (keyWidth s) x ++
        (if row.1.1 < 2 then slice (i + keyWidth s) s.hash.L x else []) →
      f.atKey s i x (row.2.take (keyWidth s))) : f.table s x := by
  obtain ⟨i,room,eq⟩ := (expansion_table s x p key).answers row mem
  exact ⟨p,key,row,mem,i,room,eq,select i room eq⟩

/-- The only ideal outcomes left to simulate are those on which
no table entry yielded a fresh authenticated record for this family. -/
public theorem Family.schedule (f : Family Ω q) (cost : Adequate d plan en q)
    (offer : Offered s) (record : RecordSecurity q.records ε)
    (schedule : KeyScheduleSecurity (q.limits 16) δ)
    (fit : scheduleWidth s ≤ n) (expand : Compiler Ω (q.limits 16)) :
    let law' := law d.law q n
    let ch := scheduleChallenge d.law q n s fit expand
    let run := fun b => ch.event (fun p => expandGuess s p b)
    law'.probability (run false) ≤
      1520 * ε + law'.probability (fun x => run true x ∧ ¬ f.table s x) + δ := by
  let ch := scheduleChallenge d.law q n s fit expand
  have gap := ch.gap (fun p => expandGuess s p false) (fun p => expandGuess s p true)
    (schedule.2 s offer _ _ ch.uniform)
  refine Rat.le_trans gap.1 (Rat.add_le_add_right.mpr ?_)
  refine Rat.le_trans ((law d.law q n).probability_le_add ?_)
    (Rat.add_le_add_right.mpr (f.table_bound cost offer record fit))
  exact fun _ _ no yes => Classical.byContradiction (fun miss => no ⟨yes,miss⟩)

end TlsAuthentication.Foundations.Origins.SessionCut.Batch
