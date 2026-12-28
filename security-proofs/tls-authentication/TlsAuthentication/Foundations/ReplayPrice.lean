module

public import TlsAuthentication.Foundations.ReplayMass
public import TlsAuthentication.Foundations.ReplaySparse
import all TlsAuthentication.Foundations.ReplayCount

/-!
# Charging only the input positions needed on the selected rows

The deployed player still receives the original input. Its gates read
the selected positions directly. The large addresses of those wires
are included in the bound. This is one compiler, with no optimality claim.
-/

namespace TlsAuthentication.Foundations.Authority
open Targets Composition Experiment Spec.TlsConn

variable {Ω S : Type} {d : Deployment Ω S} {plan : ServicePlan S}
  {en : Enrollment Ω} {q : Resources} {e : Advantages}

@[expose] public def sparseCost (q : Resources) (count : Nat) : Nat :=
  Lookup.projectBudget q.endpoint (min q.endpoint (count - 1)) 16384 count + 54

public theorem sparseCost_mono {m n : Nat} (h : m ≤ n) : sparseCost q m ≤ sparseCost q n :=
  Nat.add_le_add_right (Lookup.projectBudget_mono
    (by omega) h) _

public theorem sparse_synthesize (env : Conditional.Environment d plan en q)
    (a : d.Attacker) (z : Advice d) (R : Ω → Bytes → Prop)
    (only : ∀ ω x, R ω x → Delivered d plan q a z ω x) :
    ∃ replay : Extract.Replay,
      replay.size + 54 ≤ sparseCost q (ReplayTable.rowCount d.law (authorityInput d.game en.book) R) ∧
      ∀ ω, d.law.support ω → ∀ x, R ω x → x <+: replay.bytes (authorityInput d.game en.book ω) := by
  have fits (ω : Ω) (hw : d.law.support ω) :
      (authorityInput d.game en.book ω).length ≤ q.endpoint :=
    Nat.le_trans (Nat.le_add_right _ _) (env.cost.size.material ω hw)
  have outputs (ω : Ω) (_ : d.law.support ω) (x : Bytes) (hx : R ω x) : x.length ≤ 16384 := by
    obtain ⟨_,_,_,done,_,_,_,_,_,cap,rfl⟩ := only ω x hx
    exact Recorder.captured_cap (Recorder.actual_advances _ _) done cap
  obtain ⟨r,size,cover⟩ := ReplayTable.sparse_replay_min d.law (authorityInput d.game en.book)
    R q.endpoint 16384 fits outputs (fun _ _ hu hv same _ _ one two =>
      delivered_unique env a z hu hv same (only _ _ one) (only _ _ two))
  exact ⟨r,Nat.add_le_add_right size _,cover⟩

@[expose] public noncomputable def edgeCount (d : Deployment Ω S) (plan : ServicePlan S)
    (en : Enrollment Ω) (q : Resources) (a : d.Attacker) (z : Advice d) (i : Nat) : Nat :=
  ReplayTable.rowCount d.law (authorityInput d.game en.book) (EdgeRow d plan en q a z i)

/-- The only extra premise here is a count of distinct input encodings
in the partial relation. The allowed number can depend on the work limit. -/
public theorem authorization_of_sparse_cost (env : Conditional.Environment d plan en q)
    (work : ∀ a z i, i < 16384 → sparseCost q (edgeCount d plan en q a z i) ≤ q.work)
    (ca : AuthorityIntegrity d.game en.book (q.limits 0) e.authority)
    (v : VerifiedImplementation d.address) (r : Recorder) (hr : Recording d r) :
    d.game.AuthorizationBound r (budget d v plan q e) := by
  refine authorization_of_edge_replay env ca ?_ v r hr
  intro a z i hi
  obtain ⟨replay,price,ok⟩ := sparse_synthesize env a z (EdgeRow d plan en q a z i) (fun _ _ h => h.1)
  exact ⟨replay,Nat.le_trans price (work a z i hi),ok⟩

/-- A regression for the *upper estimate* at the numerical calibration.
The second inequality says nothing about a lower bound on circuit size. -/
public theorem sparse_threshold :
    sparseCost Calibration.resources 10948699 ≤ Calibration.resources.work ∧
      Calibration.resources.work < sparseCost Calibration.resources 10948700 := by
  decide +kernel

public theorem calibrated_sparse (env : Conditional.Environment d plan en Calibration.resources)
    (rows : ∀ a z i, i < 16384 → edgeCount d plan en Calibration.resources a z i ≤ 10948699)
    (ca : AuthorityIntegrity d.game en.book (Calibration.resources.limits 0) e.authority)
    (v : VerifiedImplementation d.address) (r : Recorder) (hr : Recording d r) :
    d.game.AuthorizationBound r (budget d v plan Calibration.resources e) :=
  authorization_of_sparse_cost env
    (fun a z i hi => Nat.le_trans (sparseCost_mono (rows a z i hi)) sparse_threshold.1) ca v r hr

/-- At the example's particular error value, the independent key-mass
argument accepts up to 2^64 distinct rows per offset and advice. -/
public theorem calibrated_mass (env : Conditional.Environment d plan en Calibration.resources)
    (rows : ∀ a z i, i < 16384 → edgeCount d plan en Calibration.resources a z i ≤ 2^64)
    (v : VerifiedImplementation d.address) (r : Recorder) (hr : Recording d r) :
    d.game.AuthorizationBound r (budget d v plan Calibration.resources Calibration.errors) :=
  authorization_of_row_mass env
    (fun a i hi => ⟨2^64, by decide +kernel, fun z => rows a z i hi⟩) v r hr

public theorem rows_le_project_work (indices : List Nat) (out : Nat) (table : List Lookup.Row)
    (offset : Nat) : table.length ≤ (Lookup.project indices out table).work offset := by
  have count := ReplayTable.rows_le_gates indices.length out table.length
  rw [← Lookup.gate_count, ← Lookup.rewire_length indices 0] at count
  have op := Nat.le_trans count (ReplayTable.operands _)
  exact Nat.le_trans op (Nat.le_trans (Nat.le_add_right _ _)
    (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_add_right _ _)))

/-- Even if we discard every overrun and failure before building the
table, the row-per-delivered-input construction exceeds the calibrated
limit for at least one choice of independent advice. No primitive game
bound, TLS security conclusion or concrete witness is used. -/
public theorem delivered_table_ineligible {v : VerifiedImplementation d.address}
    {relay : d.Attacker} (env : Conditional.Environment d plan en Calibration.resources)
    (errors : e.Nonnegative) (small : (budget d v plan Calibration.resources e).total ≤ maxRisk)
    (live : Interoperates d relay minDelivery) :
    ∃ z, ∀ (indices : List Nat) (out : Nat) (table : List Lookup.Row) (offset : Nat),
      ReplayTable.rowCount d.law (authorityInput d.game en.book)
        (Delivered d plan Calibration.resources relay z) ≤ table.length →
      ¬ Oracle.Eligible (Calibration.resources.limits 0)
        ((Lookup.project indices out table).player offset) := by
  obtain ⟨z,many⟩ := delivery_rows env errors small live
  refine ⟨z,?_⟩
  intro indices out table offset count ok
  have terminal : ((Lookup.project indices out table).player offset).final.size ≤
      Calibration.resources.work := Nat.le_trans (Nat.le_add_left _ _) ok.2
  rw [Extract.Replay.final_size] at terminal
  exact Nat.not_lt_of_le
    (Nat.le_trans count (Nat.le_trans (rows_le_project_work indices out table offset)
      (Nat.le_trans terminal (by decide : Calibration.resources.work ≤ 2^127)))) many

end TlsAuthentication.Foundations.Authority
