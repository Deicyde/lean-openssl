module

public import TlsAuthentication.Foundations.CaPathInventory
import all TlsAuthentication.Foundations.CaExactBound

/-!
# Split the original CA allowance between two kinds of evidence

For each fixed advice value, combine raw outputs of rewired rounds
with a dictionary of issuer keys. An individual capture needs only one
of these explanations. The dictionary need not name a certificate.
-/

namespace TlsAuthentication.Foundations.Authority.Cut
open Targets Composition Experiment Circuit Spec.TlsConn

variable {Ω S : Type} {d : Deployment Ω S} {plan : ServicePlan S} {en : Enrollment Ω}
  {q : Resources} {e : Advantages} {a : d.Attacker} {z : Advice d}

@[expose] public def Mixed (d : Deployment Ω S) (plan : ServicePlan S) (en : Enrollment Ω)
    (q : Resources) (e : Advantages) (a : d.Attacker) (z : Advice d) :=
  ∃ (n : Nat) (trials : Nat → Exact.Trial d.limits) (keys : List Key),
    (n : Rat) * e.authority + (keys.length : Rat) * keyMassLimit ≤ e.issuance ∧
    ∀ u body key k, d.law.support u → Source d plan q a z u body key →
      (en.book u).ForgeryUnder (select (en.book u) (d.publicInput u).epoch body) k →
      k ∈ keys ∨ ∃ j, j < n ∧ (trials j).candidate (authorityInput d.game en.book u) =
        select (en.book u) (d.publicInput u).epoch body

public theorem Large.no_mix (h : Large d plan en q e a z)
    (env : Conditional.Environment d plan en q)
    (ca : AuthorityIntegrity d.game en.book (q.limits 0) e.authority) :
    ¬ Mixed d plan en q e a z := by
  rintro ⟨n,trials,keys,budget,covered⟩
  have paid := d.law.union_bound n (fun j => Exact.Hit d plan en (fun _ => trials j))
    e.authority (fun j _ => Exact.hit_bound (e := e) env ca _)
  apply Rat.not_le.mpr h
  refine Rat.le_trans (d.law.probability_le_add ?_) (Rat.le_trans
    (Rat.add_le_add_right.mpr paid)
    (Rat.le_trans (Rat.add_le_add_left.mpr (Exact.issuer_bound env keys)) budget))
  rintro w hw absent ⟨_,u,body,key,hu,eq,source,rfl⟩
  have forged := (source.new_edge env hu).2.2.1
  obtain ⟨k,win⟩ := (forgery_iff _ _).mp forged
  have book := env.registry.replay_book env.enrollment hu hw
    (fun i => congrArg (fun bs => Circuit.wire bs i) eq)
  rcases covered u body key k hu source win with listed | ⟨j,lt,same⟩
  · obtain ⟨der,mem,issuer,_,read,hk,_⟩ := win
    exact (absent ⟨k,listed,book ▸ (show IssuerKeyPresent (en.book u) k from
      ⟨der,mem,issuer,read,hk⟩)⟩).elim
  · refine ⟨j,lt,?_⟩
    change (en.book w).Forgery ((trials j).candidate (authorityInput d.game en.book w))
    rw [← eq,same,← book]
    exact forged

end TlsAuthentication.Foundations.Authority.Cut
