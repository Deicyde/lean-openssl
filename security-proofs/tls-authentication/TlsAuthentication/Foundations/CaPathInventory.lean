module

public import TlsAuthentication.Foundations.CaPath
public import TlsAuthentication.Foundations.CopyMove
import all TlsAuthentication.Foundations.CaPathCut
import all TlsAuthentication.Foundations.CaPathSelect

/-!
# How much the selected field must vary in a putative exception

The selector ignores issuance rows. Its variation cannot be covered
by a small dictionary of raw certificates or of issuer keys, even when
a dictionary is chosen separately for the fixed program and advice.
-/

namespace TlsAuthentication.Foundations.Authority.Cut
open Targets Composition
open Spec.X509 (Certificate)

private theorem first_congr {ca cb : Authority} (same : keys ca = keys cb)
    (chain : List Certificate) : first ca chain = first cb chain := by
  have lookup (c : Certificate) : recognized ca c = recognized cb c := by
    simp only [recognized,same]
  induction chain with
  | nil => rfl
  | cons c cs ih =>
    cases cs with
    | nil => rfl
    | cons p rest => rw [first,first,lookup,ih]

/-- An equality of computed public key lists suffices. An arbitrary
change to the entire issuance table leaves the answer unchanged. -/
public theorem select_congr {ca cb : Authority} (roots : ca.roots = cb.roots)
    (same : keys ca = keys cb) (epoch : Nat) (body : Bytes) :
    select ca epoch body = select cb epoch body := by
  have eq : first ca = first cb := funext (first_congr same)
  simp only [select,roots,eq]

public theorem select_ignores_issuance (ca : Authority) (issued : List Issuance)
    (epoch : Nat) (body : Bytes) :
    select {ca with issued := issued} epoch body = select ca epoch body :=
  select_congr (ca := {ca with issued := issued}) (cb := ca) rfl rfl epoch body

variable {Ω S : Type} {d : Deployment Ω S} {plan : ServicePlan S}
  {en : Enrollment Ω} {q : Resources} {e : Advantages} {a : d.Attacker} {z : Advice d}

public theorem Large.outside_fields (h : Large d plan en q e a z)
    (env : Conditional.Environment d plan en q)
    (ca : AuthorityIntegrity d.game en.book (q.limits 0) e.authority)
    (fields : List Bytes) (short : fields.length ≤ 16384) :
    ∃ u body key, d.law.support u ∧ Source d plan q a z u body key ∧
      select (en.book u) (d.publicInput u).epoch body ∉ fields := by
  let move := fun j : Nat => (⟨0,0,(fields[j]?.getD []).take 16384,[]⟩ : Oracle.Move)
  let ps := fun j => Oracle.CopyMove.player 0 (move j)
  have ok : ∀ j, j < 16384 → Oracle.Eligible (q.limits 0) (ps j) := by
    intro j _
    apply Oracle.CopyMove.eligible_of_size
    have low := env.cost.size.network
    have cap := env.cost.traffic
    have pay := Nat.le_trans (Nat.mul_le_mul_left q.endpoint
      (Nat.succ_le_succ env.cost.depth)) env.cost.simulation
    change 5*0 + 31*(((fields[j]?.getD []).take 16384).length + 0) + 148 ≤ q.work
    rw [List.length_take]
    omega
  obtain ⟨u,body,key,hu,source,edge,none⟩ := h.escape env ca ps ok
  refine ⟨u,body,key,hu,source,?_⟩
  intro inList
  obtain ⟨j,hj,eq⟩ := List.mem_iff_getElem.mp inList
  have len := Nat.le_trans edge.1.1.length_le (source.new_edge env hu).1
  apply none j (Nat.lt_of_lt_of_le hj short)
  unfold Wins ps
  rw [Oracle.CopyMove.run 0 (move j) (by exact Nat.zero_lt_succ _) (by exact Nat.zero_lt_succ _)]
  simp only [move,List.getElem?_eq_getElem hj,Option.getD_some,eq,List.take_of_length_le len]
  exact edge.2.1

public theorem Large.calibrated_keys
    (h : Large d plan en Calibration.resources Calibration.errors a z)
    (env : Conditional.Environment d plan en Calibration.resources)
    (ks : List Key) (small : ks.length ≤ 2^78) :
    ∃ u body key k, d.law.support u ∧ Source d plan Calibration.resources a z u body key ∧
      (en.book u).ForgeryUnder (select (en.book u) (d.publicInput u).epoch body) k ∧ k ∉ ks := by
  apply h.outside_keys env ks
  exact Rat.le_trans (Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr small)
    (by unfold keyMassLimit; decide +kernel)) (by decide +kernel)

end TlsAuthentication.Foundations.Authority.Cut
