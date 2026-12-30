module

public import TlsAuthentication.Foundations.SessionSourceIssued
import all TlsAuthentication.Foundations.SessionProductChannel
import all TlsAuthentication.Foundations.SessionProductSlice
import all TlsAuthentication.Foundations.SessionProductExpand
import all TlsAuthentication.Foundations.SessionSealReserve
import all TlsAuthentication.Foundations.SessionSealSchedule
import all TlsAuthentication.Foundations.Channel
import all TlsAuthentication.Foundations.Oracle
import all TlsAuthentication.Foundations.Service
import all tls.KeySchedule

/-!
# Source families with the record-key interval erased

The remaining reserve starts its right half with the Finished bytes.
A family may compute the service input path and the terminal circuit
from the complementary draw. No such path is selected using a hit.
-/

namespace TlsAuthentication.Foundations.Origins.SessionCut.Batch
open Targets Composition Experiment Spec.TlsConn Spec.Tlsext Spec.Tls13 Service
open Channel Oracle SessionBridge SessionProduct

variable {Ω S : Type} {d : Deployment Ω S} {plan : ServicePlan S} {s : Suite}
  {q : Resources} {n id : Nat} {x : Draw Ω}

private theorem walk_prefix (plan : ServicePlan S) (p : PublicInput) (id : Nat)
    (tape : Bytes) (sign : Key → SignatureScheme → Bytes → Option Bytes)
    (slot : Slot) (packets : List Bytes) {pair : Suite × Source}
    (ok : walk plan p id tape sign slot packets = some pair) :
    ∃ prior packet after, packets = prior ++ packet :: after ∧
      walk plan p id tape sign slot prior = none ∧
      ∀ later, walk plan p id tape sign slot (prior ++ packet :: later) = some pair := by
  induction packets generalizing slot with
  | nil => rw [walk] at ok; contradiction
  | cons packet more ih =>
    rw [walk] at ok
    split at ok
    · contradiction
    · rename_i choose
      obtain ⟨prior,last,after,rfl,empty,stable⟩ := ih _ ok
      refine ⟨packet :: prior,last,after,rfl,?_,?_⟩
      · simpa only [walk,choose] using empty
      · intro later
        simpa only [List.cons_append,walk,choose] using stable later
    · rename_i first hrr choose
      obtain ⟨prior,last,after,rfl,empty,stable⟩ := ih _ ok
      refine ⟨packet :: prior,last,after,rfl,?_,?_⟩
      · simpa only [walk,choose] using empty
      · intro later
        simpa only [List.cons_append,walk,choose] using stable later
    · rename_i draft choose
      refine ⟨[],packet,more,rfl,rfl,?_⟩
      intro later
      simpa only [List.nil_append,walk,choose] using ok

public theorem inspect_prefix {srv : Server S} {st : S} {packets : List Bytes}
    {pair : Suite × Source} (ok : inspect srv plan st id packets = some pair) :
    ∃ prior packet after, packets = prior ++ packet :: after ∧
      inspect srv plan st id prior = none ∧
      ∀ later, inspect srv plan st id (prior ++ packet :: later) = some pair :=
  walk_prefix _ _ _ _ _ _ _ ok

@[expose] public def finishedBytes (s : Suite) (aux : Outside Ω) : Bytes :=
  aux.2.take s.hash.L

public theorem finished_slice (s : Suite) (i : Nat) (x : Draw Ω) :
    finishedBytes s (outside i (keyWidth s) x) = slice (i + keyWidth s) s.hash.L x := by
  unfold finishedBytes outside slice
  dsimp only
  rw [List.drop_drop]

/-- Use a fixed input policy at each possible key offset. The policy
and selector can use the same complementary draw. -/
@[expose] public def serviceFamily (d : Deployment Ω S) (plan : ServicePlan S) (id : Nat)
    (s : Suite) (paths : Nat → Outside Ω → List Bytes)
    (selectors : Nat → Outside Ω → Selector q) : Family Ω q where
  parts i aux :=
    match inspect d.server plan (d.initial aux.1.1.1) id (paths i aux) with
    | none => []
    | some (suite,src) => src.parts suite (finishedBytes s aux)
  limit := by
    intro i aux
    split
    · exact Nat.zero_le _
    · exact Source.limit _ _ _
  test := selectors

/-- On each supported ideal run the literal queries use exactly the
Finished suffix of the actual server-handshake row. This applies to
cached rows as well. The path argument is a function of the complement,
with the sampled key and IV removed. -/
public theorem server_row (d : Deployment Ω S) (plan : ServicePlan S) (id : Nat)
    (s : Suite) (paths : Nat → Outside Ω → List Bytes)
    (selectors : Nat → Outside Ω → Selector q)
    (fit : scheduleWidth s ≤ n) (hw : (law d.law q n).support x)
    (p : EligiblePlayer (q.limits 16)) (key : s.hash.Digest)
    (row : SessionProduct.Entry) (server : row.1.1 = 1)
    (mem : row ∈ (Oracle.run p.val [] (expandStep s key true)
      {coins := (slice 0 (scheduleWidth s) x).drop s.hash.L}).1.used) :
    let f := serviceFamily d plan id s paths selectors
    ∃ i, i + blockWidth s ≤ scheduleWidth s ∧
      let aux := outside i (keyWidth s) x
      row.2 = slice i (keyWidth s) x ++ finishedBytes s aux ∧
      row.2.take (keyWidth s) = slice i (keyWidth s) x ∧
      row.2.drop (keyWidth s) = finishedBytes s aux ∧
      (finishedBytes s aux).length = s.hash.L ∧
      ∀ src, inspect d.server plan (d.initial (project x)) id (paths i aux) = some (s,src) →
        f.parts i aux = src.parts s (row.2.drop (keyWidth s)) ∧
        ∀ past, ((player (f.parts i aux) (f.test i aux).last).queries.map
          (fun u => (eval u past).left)) =
          (src.parts s (row.2.drop (keyWidth s))).map
            (fun body => request ContentType.handshake body 0) := by
  obtain ⟨i,room,eq⟩ := (expansion_table s x p key).answers row mem
  have fits : i + keyWidth s ≤ n := by unfold blockWidth at room; omega
  have width : (slice i (keyWidth s) x).length = keyWidth s :=
    ((reserve_split d.law q n).interval i (keyWidth s) fits).uniform.1 x hw
  have cap : i + keyWidth s + s.hash.L ≤ n := by unfold blockWidth at room; omega
  have finish : (slice (i + keyWidth s) s.hash.L x).length = s.hash.L :=
    ((reserve_split d.law q n).interval (i + keyWidth s) s.hash.L cap).uniform.1 x hw
  simp only [server,show 1 < 2 by decide,↓reduceIte,← finished_slice] at eq
  refine ⟨i,room,eq,?_,?_,?_,?_⟩
  · rw [eq,List.take_left' width]
  · rw [eq,List.drop_left' width]
  · rwa [finished_slice]
  · intro src built
    have same : (serviceFamily d plan id s paths selectors).parts i (outside i (keyWidth s) x) =
        src.parts s (row.2.drop (keyWidth s)) := by
      rw [eq,List.drop_left' width]
      change (match inspect d.server plan (d.initial (project x)) id
        (paths i (outside i (keyWidth s) x)) with
        | none => []
        | some (suite,src) => src.parts suite (finishedBytes s (outside i (keyWidth s) x))) = _
      rw [built]
    refine ⟨same,fun past => ?_⟩
    rw [same]
    exact Source.literal_queries _ _ _ _ _

end TlsAuthentication.Foundations.Origins.SessionCut.Batch
