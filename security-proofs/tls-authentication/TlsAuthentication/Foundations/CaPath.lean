module

public import TlsAuthentication.Foundations.CaPathCapture
public import TlsAuthentication.Foundations.CaExactBound
import all TlsAuthentication.Foundations.CaExactBound

/-!
# A single selected field and the original authority allowance

No union over Certificate byte offsets is needed to identify the winning
field. A violation of authorization requires one supported advice cell
where its candidate relation exceeds the *full* issuance allowance. In
that same cell, any 16,384 eligible CA players simultaneously miss some
fresh denied capture. Their outputs need not equal the chosen certificate:
winning with any other certificate would count too.
-/

namespace TlsAuthentication.Foundations.Authority.Cut
open Targets Experiment Composition Spec.TlsConn
open Targets.Recorder (instrument actual)

variable {Ω S : Type} {d : Deployment Ω S} {plan : ServicePlan S}
  {en : Enrollment Ω} {q : Resources} {e : Advantages}
  {a : d.Attacker} {z : Advice d} {r : Recorder}

@[expose] public def Large (d : Deployment Ω S) (plan : ServicePlan S) (en : Enrollment Ω)
    (q : Resources) (e : Advantages) (a : d.Attacker) (z : Advice d) : Prop :=
  e.issuance < d.law.probability (fun ω => ∃ raw, Candidate d plan en q a z ω raw)

public theorem authorization_or_large (env : Conditional.Environment d plan en q)
    (v : VerifiedImplementation d.address) (hr : Recording d r) (e : Advantages) :
    d.game.AuthorizationBound r (budget d v plan q e) ∨
      ∃ a z, Large d plan en q e a z := by
  by_cases many : ∃ a z, Large d plan en q e a z
  · exact .inr many
  left
  have full := Recorder.actual_recording d env.clock env.framing
  apply (d.game.authorization_bound_independent full.all hr.all _).mp
  intro a
  let fresh := fun ω => ∃ body key, Source d plan q a (advice d plan ω) ω body key
  have upper : d.law.probability fresh ≤ e.issuance := by
    refine d.law.selection_bound_of_joint (advice d plan) en.seed _
      (fun z ω => ∃ raw, Candidate d plan en q a z ω raw) _ ?_
      (fun z => Rat.not_lt.mp (fun high => many ⟨a,z,high⟩)) ?_ ?_
    · rintro ω hw ⟨body,key,h⟩
      exact ⟨_,ω,body,key,hw,rfl,h,rfl⟩
    · intro w seed
      rw [d.law.probability_congr (Q := fun ω => en.seed ω = seed ∧ advice d plan ω = w)
        (fun _ _ => and_comm),Rat.mul_comm]
      exact env.coins.seed_grid seed w
    · intro w u v hu hv eq
      simp only [Candidate,env.registry.authorityInput_eq hu hv eq]
  refine Rat.le_trans (d.law.probability_le_add ?_)
    (Rat.le_trans (Rat.add_le_add_right.mpr upper)
      (Rat.add_le_add_left.mpr (Conditional.le_worst d (Meter.Overrun d q.draws) a)))
  rintro ω _ within ⟨view,done,yes,hf,last,t,b,w,cap,denied⟩
  exact ⟨_,_,rfl,within,view,done,yes,hf,last,t,b,w,cap,denied,rfl,rfl⟩

@[expose] public def Wins (d : Deployment Ω S) (en : Enrollment Ω)
    (p : Oracle.Player) (ω : Ω) : Prop :=
  (en.book ω).Forgery
    (Oracle.run p (authorityInput d.game en.book ω) (fun _ _ => ((), [])) ()).2.left

/-- Keep the same advice and program throughout. The uncovered mass
retains the entire unused part of the 16,384 charges. -/
public theorem Large.uncovered (h : Large d plan en q e a z)
    (ca : AuthorityIntegrity d.game en.book (q.limits 0) e.authority)
    (m : Nat) (players : Nat → Oracle.Player)
    (ok : ∀ j, j < m → Oracle.Eligible (q.limits 0) (players j)) :
    e.issuance < (m : Rat) * e.authority + d.law.probability (fun ω =>
      (∃ raw, Candidate d plan en q a z ω raw) ∧
        ∀ j, j < m → ¬ Wins d en (players j) ω) := by
  have paid := d.law.union_bound m (fun j => Wins d en (players j)) e.authority
    (fun j hj => ca _ (ok j hj))
  apply Rat.not_le.mp
  intro low
  apply Rat.not_le.mpr h
  refine Rat.le_trans (d.law.probability_le_add ?_)
    (Rat.le_trans (Rat.add_le_add_right.mpr paid) low)
  intro ω _ no hit
  exact Classical.byContradiction fun none =>
    no ⟨hit,fun j hj found => none ⟨j,hj,found⟩⟩

public theorem Large.escape (h : Large d plan en q e a z)
    (env : Conditional.Environment d plan en q)
    (ca : AuthorityIntegrity d.game en.book (q.limits 0) e.authority)
    (players : Nat → Oracle.Player)
    (ok : ∀ j, j < 16384 → Oracle.Eligible (q.limits 0) (players j)) :
    ∃ u body key, d.law.support u ∧ Source d plan q a z u body key ∧
      NewEdge (en.book u) body key (select (en.book u) (d.publicInput u).epoch body) ∧
      ∀ j, j < 16384 → ¬ Wins d en (players j) u := by
  apply Classical.byContradiction
  intro no
  apply Rat.not_le.mpr h
  have paid := d.law.union_bound 16384 (fun j => Wins d en (players j)) e.authority
    (fun j hj => ca _ (ok j hj))
  refine Rat.le_trans ?_ paid
  rw [← Rat.add_zero (d.law.probability (fun ω => ∃ j, j < 16384 ∧ Wins d en (players j) ω)),
    ← d.law.probability_false]
  apply d.law.probability_le_add
  rintro ω hw _ ⟨raw,u,body,key,hu,eq,source,_⟩
  apply Classical.byContradiction
  intro none
  refine no ⟨u,body,key,hu,source,(source.new_edge env hu).2,?_⟩
  intro j hj win
  have book := env.registry.replay_book env.enrollment hu hw
    (fun i => congrArg (fun bs => Circuit.wire bs i) eq)
  unfold Wins at win
  rw [book,eq] at win
  exact none ⟨j,hj,win⟩

/-- An exception cannot be confined to a small set of issuer keys.
These are the keys of the actual unissued edges selected by the cut. -/
public theorem Large.outside_keys (h : Large d plan en q e a z)
    (env : Conditional.Environment d plan en q) (ks : List Key)
    (small : (ks.length : Rat) * keyMassLimit ≤ e.issuance) :
    ∃ u body key k, d.law.support u ∧ Source d plan q a z u body key ∧
      (en.book u).ForgeryUnder (select (en.book u) (d.publicInput u).epoch body) k ∧
      k ∉ ks := by
  apply Classical.byContradiction
  intro no
  apply Rat.not_le.mpr h
  refine Rat.le_trans ?_ (Rat.le_trans (Exact.issuer_bound env ks) small)
  rw [← Rat.add_zero (d.law.probability (fun ω => ∃ k ∈ ks, IssuerKeyPresent (en.book ω) k)),
    ← d.law.probability_false]
  apply d.law.probability_le_add
  rintro ω hw _ ⟨_,u,body,key,hu,eq,source,rfl⟩
  obtain ⟨k,win⟩ := (forgery_iff _ _).mp (source.new_edge env hu).2.2.1
  have listed := Classical.byContradiction (fun miss => no ⟨u,body,key,k,hu,source,win,miss⟩)
  have book := env.registry.replay_book env.enrollment hu hw
    (fun i => congrArg (fun bs => Circuit.wire bs i) eq)
  obtain ⟨der,mem,issuer,_,read,hk,_⟩ := win
  exact ⟨k,listed,book ▸ (show IssuerKeyPresent (en.book u) k from ⟨der,mem,issuer,read,hk⟩)⟩

end TlsAuthentication.Foundations.Authority.Cut
