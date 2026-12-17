module

public import TlsAuthentication.Foundations

/-!
# Checked composition for the fixed TLS client

The inputs to this file are the explicit model, recording and reduction
obligations. No admitted security theorem is imported. Both event inclusions,
both implementation transfers and the success bound are checked below.
-/

namespace TlsAuthentication.Conditional
open Targets Foundations Composition Spec.TlsConn Experiment

variable {Ω S : Type} {d : Deployment Ω S} {v : VerifiedImplementation d.address}
  {plan : ServicePlan S} {en : Enrollment Ω} {e : Advantages} {q : Resources}
  {b : Budget} {relay : d.Attacker} {r : Recorder}

public theorem delivery_lt_one {relay : d.Attacker} {b : Rat} (h : Interoperates d relay b) :
    b < 1 := by
  have step {x : Rat} (hlt : b < x) (hle : x ≤ 1) : b < 1 := by
    apply Rat.lt_iff_le_and_not_ge.mpr
    exact ⟨Rat.le_trans (Rat.le_of_lt hlt) hle, fun hb =>
      (Rat.not_lt.mpr (Rat.le_trans hle hb)) hlt⟩
  exact step h.2 (d.law.probability_bounds _).2

public theorem worst_nonneg (d : Deployment Ω S) (E : d.Attacker → Ω → Prop) :
    0 ≤ worst d E := by
  unfold worst
  rw [Rat.div_def]
  exact Rat.mul_nonneg Rat.natCast_nonneg (Rat.le_of_lt (Rat.inv_pos.mpr d.law.total_pos))

private theorem components (h : e.Nonnegative) (d : Deployment Ω S)
    (v : VerifiedImplementation d.address) (plan : ServicePlan S) (q : Resources) :
    let b := budget d v plan q e
    0 ≤ b.transcript ∧ 0 ≤ b.pki ∧ 0 ≤ b.signature ∧ 0 ≤ b.session ∧ 0 ≤ b.coverage := by
  obtain ⟨hg,ha,hs,hh,hx,hk,hf,hr⟩ := h
  have wi := worst_nonneg d (Meter.Overrun d q.draws)
  have ca : 0 ≤ e.issuance := Rat.mul_nonneg (by decide) ha
  have two : (0:Rat) ≤ 2 := by decide
  have hash := Rat.mul_nonneg two hh
  have tail := Rat.mul_nonneg two wi
  have key : 0 ≤ e.link plan.slots q.shares (attempts d.limits) := by
    unfold Advantages.link
    dsimp only
    refine Rat.add_nonneg (Rat.add_nonneg (Rat.add_nonneg hg hash)
      (Rat.mul_nonneg (Rat.mul_nonneg (Rat.mul_nonneg (by decide) Rat.natCast_nonneg)
        Rat.natCast_nonneg) (Rat.add_nonneg (Rat.add_nonneg hx hk)
          (Rat.mul_nonneg (Rat.mul_nonneg two Rat.natCast_nonneg) (Rat.add_nonneg hf hr))))) ?_
    rw [Rat.div_def]
    exact Rat.mul_nonneg (Rat.mul_nonneg Rat.natCast_nonneg Rat.natCast_nonneg)
      (Rat.le_of_lt (Rat.inv_pos.mpr (Rat.pow_pos (by decide))))
  exact ⟨Rat.add_nonneg (Rat.add_nonneg (Rat.add_nonneg (Rat.add_nonneg ca hs) hg) hash) tail,
    Rat.add_nonneg ca wi, Rat.add_nonneg hs wi, Rat.add_nonneg key wi, worst_nonneg d _⟩

private theorem add_bounds {a b c d : Rat} (p : a ≤ b) (q : c ≤ d) :
    a + c ≤ b + d :=
  Rat.le_trans (Rat.add_le_add_right.mpr p) (Rat.add_le_add_left.mpr q)

/-- Causal delivery excludes compromise and therefore entails freshness. -/
public theorem delivered_fresh {h : History} {view : Experiment.Observation} (p : PublicInput)
    (delivery : Delivered h view) : Fresh p h := by
  obtain ⟨_,⟨_, allowed, _⟩, _⟩ := delivery
  intro k _ hk
  exact allowed (.corrupt k) hk

/-- Every raw success outside covered agreement is charged either as
a reference authentication failure or as an uncovered sample. -/
public theorem delivery_loss
    (risk : d.game.strongRisk (spec d.address) r relay ≤ b.reference)
    (coverage : d.law.probability (fun ω =>
      ¬ Covered v (d.game.sample relay ω).input) ≤ b.coverage) :
    d.law.probability (Raw d relay) ≤ d.law.probability (Good d v r relay) + b.total := by
  let trials := fun ω => (d.game.sample relay ω).input
  let raw := Observed (spec d.address) trials (fun ω view =>
    (Call.connect, Result.ret 1) ∈ view.log ∧ Delivered (d.game.log relay ω view) view)
  let good := Observed (spec d.address) trials (fun ω view =>
    Covered v (trials ω) ∧ (Call.connect, Result.ret 1) ∈ view.log ∧
      Delivered (d.game.log relay ω view) view ∧ d.game.Agreement r relay ω view)
  let bad := Observed (spec d.address) trials (d.game.Bad r relay)
  let miss := fun ω => ¬ Covered v (trials ω)
  have split : d.law.probability raw ≤ d.law.probability good +
      d.law.probability (fun ω => bad ω ∨ miss ω) := by
    apply d.law.probability_le_add
    rintro ω _ no ⟨view, done, ok, sent⟩
    have cov : Covered v (trials ω) := Classical.byContradiction (fun h => no (.inr h))
    refine ⟨view, done, cov, ok, sent, Classical.byContradiction (fun h => no (.inl ?_))⟩
    exact ⟨view, done, ok, delivered_fresh _ sent, h⟩
  have losses : d.law.probability (fun ω => bad ω ∨ miss ω) ≤ b.total := by
    have inc : d.law.probability (fun ω => bad ω ∨ miss ω) ≤
        d.law.probability bad + d.law.probability miss :=
      d.law.probability_le_add fun _ _ no h => h.resolve_right no
    exact Rat.le_trans inc (add_bounds risk coverage)
  exact Rat.le_trans split (Rat.add_le_add_left.mpr losses)

/-- The risk and coverage bounds turn raw success strictly above the budget
into positive probability of covered, delivered agreement. No other component
of FullSpec, in particular no assumption of agreement, is used. -/
public theorem conditional_nonvacuity
    (delivery : Interoperates d relay b.total)
    (risk : d.game.strongRisk (spec d.address) r relay ≤ b.reference)
    (coverage : d.law.probability (fun ω =>
      ¬ Covered v (d.game.sample relay ω).input) ≤ b.coverage) :
    d.game.Nonvacuous v r relay := by
  have split := delivery_loss risk coverage
  refine ⟨delivery.1, ?_⟩
  change 0 < d.law.probability (Good d v r relay)
  apply Rat.lt_iff_le_and_not_ge.mpr
  refine ⟨(d.law.probability_bounds _).1, fun nonpos => ?_⟩
  have upper := Rat.add_le_add_right (c := b.total) |>.mpr nonpos
  rw [Rat.zero_add] at upper
  exact Rat.not_lt.mpr (Rat.le_trans split upper) delivery.2

private theorem unionBound (law : Law Ω) {P A B C D : Ω → Prop} {x y z w : Rat}
    (ha : law.probability A ≤ x) (hb : law.probability B ≤ y)
    (hc : law.probability C ≤ z) (hd : law.probability D ≤ w)
    (casesP : ∀ ω, law.support ω → P ω → A ω ∨ B ω ∨ C ω ∨ D ω) :
    law.probability P ≤ x + y + z + w := by
  have split (X Y Z : Ω → Prop) (i : ∀ ω, law.support ω → X ω → Y ω ∨ Z ω) :
      law.probability X ≤ law.probability Y + law.probability Z :=
    law.probability_le_add fun ω hw no h => (i ω hw h).resolve_right no
  rw [Rat.add_assoc, Rat.add_assoc]
  refine Rat.le_trans (split P A (fun ω => B ω ∨ C ω ∨ D ω) casesP) (add_bounds ha ?_)
  refine Rat.le_trans (split _ B (fun ω => C ω ∨ D ω) (fun _ _ h => h)) (add_bounds hb ?_)
  exact Rat.le_trans (split _ C D (fun _ _ h => h)) (add_bounds hc hd)

section Generic
variable {A : Type} {g : Game Ω S A}

/-- Once a real flight is captured and tied to the BIO streams, every fresh
acceptance that lacks agreement is covered by at least one of the four losses. -/
public theorem strong_bound (project : g.HistoryProjection) (capture : g.CaptureAll r)
    (time : g.ValidationTime r) (records : g.RecordFaithful r)
    (transcript : g.TranscriptBound r b) (authority : g.AuthorizationBound r b)
    (signature : g.SignatureBound r b) (session : g.SessionBound r b) (a : A) :
    g.strongRisk (spec g.address) r a ≤ b.reference := by
  refine unionBound g.law (transcript a) (authority a) (signature a)
    (session a) ?_
  rintro ω hw ⟨view, done, ok, fresh, wrong⟩
  obtain ⟨sent, world⟩ := (acceptance_iff (p := (g.sample a ω).schedule) (past := [])
    (execute_iff.mp done).1).mpr ok
  obtain ⟨last,t,wire,w,found⟩ := capture a ω view sent hw done world
  by_cases bind : wire.Binds w
  · by_cases allowed : (g.publicInput ω).Allows (g.publicInput ω).cfg.host w.key
    · by_cases prior : Prior (g.log a ω view) w
      · refine .inr (.inr (.inr ⟨view, done, ok, fresh, last, t, wire, w, found,
          bind, allowed, prior, fun unique => wrong ?_⟩))
        have sends_eq := (project a ω view hw done).2 sent world
        exact ⟨world.trans (congrArg some sends_eq.symm), last, t, wire, w, found,
          time a ω view last t wire w hw found,
          records a ω view sent last t wire w hw done world found, bind, unique⟩
      · exact .inr (.inr (.inl ⟨view, done, ok, fresh, last, t, wire, w, found,
          bind, allowed, prior⟩))
    · exact .inr (.inl ⟨view, done, ok, fresh, last, t, wire, w, found, allowed⟩)
  · exact .inl ⟨view, done, ok, fresh, last, t, wire, w, found, bind⟩

private theorem issued_mem {h : History} {id : Nat} {peer : ServerSend} {wire : Wire}
    (iss : Issued h id peer wire) : peer ∈ sends h := by
  obtain ⟨_, _, _, _, _, pre, between, after, op, cv, reply, eq, _⟩ := iss
  apply List.mem_filterMap.mpr
  refine ⟨.finish id peer, ?_, rfl⟩
  rw [eq]
  simp

/-- A matching recorded peer is a witness for the original, weaker target. -/
public theorem refinement (g : Game Ω S A) (r : Recorder) : g.Refines r := by
  intro a ω view _ done fail
  obtain ⟨fresh, sent, world, no⟩ := fail
  have ok := (acceptance_iff (p := (g.sample a ω).schedule) (past := [])
    (execute_iff.mp done).1).mp ⟨sent, world⟩
  change Fresh _ (g.referenceLog a ω) at fresh
  rw [Game.referenceLog, done] at fresh
  refine ⟨ok, fresh, fun agreement => ?_⟩
  obtain ⟨world', last, t, wire, w, found, _, _, _, id, matchesPeer, _⟩ := agreement
  obtain ⟨peer, iss, name, key, auth, _, aligned, _⟩ := matchesPeer
  have mem := issued_mem iss
  rw [← Option.some.inj (world.symm.trans world')] at mem
  have evidence : Evidence (g.sample a ω).config last w := found.2.2.2.2.2.2.2
  exact no ⟨last, found.1, found.2.1, partner_of_aligned (g.policy a) ω
    evidence auth ⟨peer, mem, name, key, iss.2.1, aligned⟩⟩

public theorem risk_bounds {v : VerifiedImplementation g.address}
    (project : g.HistoryProjection) (capture : g.CaptureAll r)
    (time : g.ValidationTime r) (records : g.RecordFaithful r)
    (transcript : g.TranscriptBound r b) (authority : g.AuthorizationBound r b)
    (signature : g.SignatureBound r b) (session : g.SessionBound r b) (cov : g.CoverageBound v b) :
    g.ReferenceSecurity r b ∧ g.Authentication v r b := by
  have ref : g.ReferenceSecurity r b := by
    intro a
    have strong := strong_bound project capture time records transcript authority
      signature session a
    refine ⟨strong, Rat.le_trans ?_ strong⟩
    unfold Game.strongRisk
    rw [← Rat.add_zero (g.law.probability _), ← g.law.probability_false]
    apply g.law.probability_le_add
    rintro ω hw _ ⟨view, done, fail⟩
    exact ⟨view, done, refinement g r a ω view hw done fail⟩
  refine ⟨ref, fun a => ⟨?_, ?_⟩⟩
  · exact Rat.le_trans (probability_le v g.law (fun ω => (g.sample a ω).input)
      (g.Bad r a)) (add_bounds (ref a).1 (cov a))
  · exact Rat.le_trans (risk_le v g.law (g.sample a) (g.policy a))
      (add_bounds (ref a).2 (cov a))

/-- Discharge the generic assembly goal without any particular choice
of deployment law, server, implementation or circuit interpreter. -/
public theorem assemble (g : Game Ω S A) (v : VerifiedImplementation g.address)
    (r : Recorder) (relay : A) (b : Budget) : g.Assemble v r relay b := by
  intro h
  exact ⟨refinement g r, risk_bounds h.projection h.capture h.epoch h.records
    h.transcript h.pki h.signature h.session h.coverage⟩

end Generic

private theorem maxBound (ms : List Nat) (init : Nat) :
    init ≤ ms.foldl Nat.max init ∧ ∀ m ∈ ms, m ≤ ms.foldl Nat.max init := by
  induction ms generalizing init with
  | nil => simp
  | cons x xs ih =>
    rw [List.foldl_cons]
    obtain ⟨a,b⟩ := ih (Nat.max init x)
    refine ⟨Nat.le_trans (Nat.le_max_left _ _) a, ?_⟩
    intro m hm
    rcases List.mem_cons.mp hm with rfl | h
    · exact Nat.le_trans (Nat.le_max_right _ _) a
    · exact b m h

public theorem le_worst (d : Deployment Ω S) (E : d.Attacker → Ω → Prop) (a : d.Attacker) :
    d.law.probability (E a) ≤ worst d E := by
  classical
  let L := (List.range (d.law.total + 1)).filter fun m =>
    decide (∃ c : d.Attacker, d.law.mass (E c) = m)
  have hm : d.law.mass (E a) ∈ L := List.mem_filter.mpr
    ⟨List.mem_range.mpr (Nat.lt_succ_of_le (d.law.mass_le_total _)), decide_eq_true ⟨a, rfl⟩⟩
  have hmax := (maxBound L 0).2 _ hm
  change (d.law.mass (E a) : Rat) / d.law.total ≤ (L.foldl Nat.max 0 : Nat) / (d.law.total : Rat)
  rw [Rat.div_def, Rat.div_def]
  exact Rat.mul_le_mul_of_nonneg_right (Rat.natCast_le_natCast.mpr hmax)
    (Rat.le_of_lt (Rat.inv_pos.mpr d.law.total_pos))

attribute [local irreducible] Game.HostUse

/-- Derive the full conditional security contract, including the maximum
uncovered mass and the relay implication. -/
public theorem compose
    (hRegistry : Registered d en) (hClock : d.game.Clock) (hCapacity : d.game.HostUse)
    (hErrors : e.Nonnegative) (hm : Model d)
    (hr : Recording d r) (red : Reductions d r (budget d v plan q e)) :
    Security d v r (budget d v plan q e) := by
  have cov : d.game.CoverageBound v (budget d v plan q e) :=
    le_worst d (fun a ω => ¬ Covered v (d.game.sample a ω).input)
  obtain ⟨ref, impl⟩ := risk_bounds hm.projection hr.all hr.time hr.records
    red.transcript red.authority red.signature red.session cov
  have refineOld := refinement d.game r
  refine ⟨hm, hr, red, cov, refineOld, ref, impl, ?_⟩
  intro relay delivery
  have live := conditional_nonvacuity delivery (ref relay).1 (cov relay)
  obtain ⟨ht,hp,hs,hse,hc⟩ := components hErrors d v plan q
  have valid : (budget d v plan q e).Valid := ⟨ht,hp,hs,hse,hc,delivery_lt_one delivery⟩
  exact ⟨⟨valid, hRegistry.handles, hm.adversaries, hm.rounds, hClock, hm.entropy,
    hCapacity, hm.history, hm.projection, hr.erases, hr.all, hr.unique, hr.time, hr.records,
    live, red.transcript, red.authority, red.signature, red.session, cov⟩, refineOld, ref, impl⟩

private theorem strict_after {a c f : Rat} (x : a < c) (y : c ≤ f) : a < f :=
  Rat.lt_iff_le_and_not_ge.mpr ⟨Rat.le_trans (Rat.le_of_lt x) y, fun no =>
    Rat.not_lt.mpr (Rat.le_trans y no) x⟩

private theorem strict_before {a c f : Rat} (x : a ≤ c) (y : c < f) : a < f :=
  Rat.lt_iff_le_and_not_ge.mpr ⟨Rat.le_trans x (Rat.le_of_lt y), fun no =>
    Rat.not_lt.mpr (Rat.le_trans no x) y⟩

public theorem target_gap : maxRisk < minDelivery := by
  unfold maxRisk minDelivery
  decide +kernel

private theorem supported {P : Ω → Prop} (law : Law Ω)
    (pos : 0 < law.probability P) : ∃ ω, law.support ω ∧ P ω := by
  apply Classical.byContradiction
  intro no
  have zero := law.probability_congr (P := P) (Q := fun _ => False)
    (fun ω h => ⟨fun hp => no ⟨ω,h,hp⟩, False.elim⟩)
  rw [zero, law.probability_false] at pos
  exact Rat.lt_irrefl pos

public theorem coverage_le_total (h : e.Nonnegative) (d : Deployment Ω S)
    (v : VerifiedImplementation d.address) (plan : ServicePlan S) (q : Resources) :
    uncovered d v ≤ (budget d v plan q e).total := by
  obtain ⟨ht,hp,hs,he,_⟩ := components h d v plan q
  have h0 := Rat.add_nonneg (Rat.add_nonneg (Rat.add_nonneg ht hp) hs) he
  have hh := (Rat.add_le_add_right (c := uncovered d v)).mpr h0
  rw [Rat.zero_add] at hh
  exact hh

/-- Independent sanity check. Calibration and raw delivery alone already force
a real, fresh, covered first connect with identical implementation replies.
No recorder, reduction, security game, or agreement assumption is used. -/
public theorem covered_success (h : e.Nonnegative)
    (small : (budget d v plan q e).total ≤ maxRisk)
    (live : Interoperates d relay minDelivery) :
    ∃ ω view, d.law.support ω ∧
      Composition.execute (spec d.address) (d.game.sample relay ω).input = .done view ∧
      Composition.execute v.impl (d.game.sample relay ω).input = .done view ∧
      Covered v (d.game.sample relay ω).input ∧ (Call.connect, Result.ret 1) ∈ view.log ∧
      Delivered (d.game.log relay ω view) view ∧
      Fresh (d.publicInput ω) (d.game.log relay ω view) := by
  let miss := fun ω => ¬ Covered v (d.game.sample relay ω).input
  have cov : d.law.probability miss ≤ maxRisk :=
    Rat.le_trans (le_worst d (fun a ω => ¬ Covered v (d.game.sample a ω).input) relay)
      (Rat.le_trans (coverage_le_total h d v plan q) small)
  apply Classical.byContradiction
  intro no
  have bound : d.law.probability (Raw d relay) ≤ d.law.probability miss +
      d.law.probability (fun _ => False) := by
    apply d.law.probability_le_add
    rintro ω hw _ ⟨view, done, ok, sent⟩ eligible
    exact no ⟨ω, view, hw, done, (Composition.compose v _ eligible).trans done,
      eligible, ok, sent, delivered_fresh _ sent⟩
  rw [d.law.probability_false, Rat.add_zero] at bound
  exact Rat.not_lt.mpr (Rat.le_trans bound (Rat.le_trans cov (Rat.le_of_lt target_gap))) live.2

/-- A delivered observation cannot be charged twice to escape the fixed
assurance threshold. The gain is a joint probability over the original law. -/
public theorem assure (security : Security d v r b)
    (small : b.total ≤ maxRisk) (live : Interoperates d relay minDelivery) :
    Assurance d v r relay b := by
  have hb := Rat.le_trans small (Rat.le_of_lt target_gap)
  have full := security.full relay ⟨live.1, strict_before hb live.2⟩
  have loss := delivery_loss (security.reference relay).1 (security.coverage relay)
  have positive : minDelivery - maxRisk < d.law.probability (Good d v r relay) :=
    Rat.sub_lt_iff.mpr (strict_after live.2 (Rat.le_trans loss (Rat.add_le_add_left.mpr small)))
  refine ⟨full, small, positive, loss, ?_⟩
  obtain ⟨ω, hw, view, done, cov, ok, sent, ag⟩ := supported d.law
    (P := Good d v r relay) (strict_before
      (Rat.le_of_lt ((Rat.lt_iff_sub_pos _ _).mp target_gap)) positive)
  exact ⟨ω, view, hw, done, (Composition.compose v _ cov).trans done, cov, ok, sent, ag⟩

end TlsAuthentication.Conditional
