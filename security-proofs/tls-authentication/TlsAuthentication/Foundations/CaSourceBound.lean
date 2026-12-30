module

public import TlsAuthentication.Foundations.CaSourceRead
import all TlsAuthentication.Foundations.SessionUnion

/-! # Charging multi-round certificate sources to the original CA game

One CA error pays for a selected field. For a whole delivered body,
use the original issuance allowance to try all byte offsets. No guess
of the packet holding a particular field or length header is needed.
-/

namespace TlsAuthentication.Foundations.Authority.Packet.Fragments
open Targets Circuit Spec.TlsConn

variable {Ω S : Type} {d : Deployment Ω S} {plan : ServicePlan S} {en : Enrollment Ω}
  {q : Resources} {e : Advantages} {a : d.Attacker} {z : Advice d} {u : Ω}

private theorem wins (env : Conditional.Environment d plan en q) (hu : d.law.support u)
    {s : Schedule d.limits}
    (h : (en.book u).Forgery (s.field (authorityInput d.game en.book u))) :
    Cut.Wins d en (s.program q) u := by
  have bound := env.cost.size.material u hu
  unfold Cut.Wins
  rw [s.run q _ (by omega) h.nonempty]
  exact h

public theorem field_bound (env : Conditional.Environment d plan en q)
    (ca : AuthorityIntegrity d.game en.book (q.limits 0) e.authority)
    (s : Advice d → Schedule d.limits) :
    d.law.probability (fun u => (en.book u).Forgery
      ((s (advice d plan u)).field (authorityInput d.game en.book u))) ≤ e.authority :=
  sampled_bound (q := q) (e := e) env.registry env.coins ca (fun z => (s z).program q)
    (fun z => (s z).eligible env.cost) _ (fun _ hu h => wins env hu h)

private theorem location (env : Conditional.Environment d plan en q) (hu : d.law.support u)
    {s : Schedule d.limits} {body : Bytes} {key : Key}
    (src : Cut.Source d plan q a z u body key)
    (pre : body <+: s.body (authorityInput d.game en.book u)) :
    ∃ j, j < 16384 ∧ (en.book u).Forgery ((s.atIndex j).field (authorityInput d.game en.book u)) := by
  obtain ⟨len,⟨_,j,lt,eq⟩,hit,_⟩ := src.new_edge env hu
  have small := Nat.lt_of_lt_of_le lt len
  refine ⟨j,small,?_⟩
  have enough := List.prefix_take_iff.mpr ⟨pre,len⟩
  rw [s.fixed small,prefix_field enough (by rw [eq]; exact hit.nonempty),eq]
  exact hit

/-- A common schedule of register windows can account for arbitrarily many
different bodies. The independent advice may determine the entire schedule. -/
public theorem body_bound (env : Conditional.Environment d plan en q)
    (ca : AuthorityIntegrity d.game en.book (q.limits 0) e.authority)
    (a : d.Attacker) (s : Advice d → Schedule d.limits) :
    d.law.probability (fun u => ∃ body key,
      Cut.Source d plan q a (advice d plan u) u body key ∧
      body <+: (s (advice d plan u)).body (authorityInput d.game en.book u)) ≤ e.issuance := by
  have paid := d.law.union_bound 16384 (fun j u => (en.book u).Forgery
    (((s (advice d plan u)).atIndex j).field (authorityInput d.game en.book u)))
    e.authority (fun j _ => field_bound (e := e) env ca (fun z => (s z).atIndex j))
  refine Rat.le_trans ?_ paid
  apply Origins.event_le
  rintro u hu ⟨body,key,src,pre⟩
  exact location env hu src pre

/-- If the fixed advice cell is excessive, a fresh denied capture must
escape even a replay using every round of the network program. -/
public theorem escape (env : Conditional.Environment d plan en q)
    (ca : AuthorityIntegrity d.game en.book (q.limits 0) e.authority)
    (large : Cut.Large d plan en q e a z) (s : Schedule d.limits) :
    ∃ u body key, d.law.support u ∧ Cut.Source d plan q a z u body key ∧
      ¬ body <+: s.body (authorityInput d.game en.book u) := by
  obtain ⟨u,body,key,hu,src,_,miss⟩ := large.escape env ca
    (fun j => (s.atIndex j).program q) (fun j _ => (s.atIndex j).eligible env.cost)
  refine ⟨u,body,key,hu,src,?_⟩
  intro pre
  obtain ⟨j,lt,hit⟩ := location env hu src pre
  exact miss j lt (wins env hu hit)

end TlsAuthentication.Foundations.Authority.Packet.Fragments
