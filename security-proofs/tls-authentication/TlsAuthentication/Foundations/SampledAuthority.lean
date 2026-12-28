module

public import TlsAuthentication.Foundations.IndepCoins
public import TlsAuthentication.Foundations.Partition
public import TlsAuthentication.Foundations.PathBound
public import TlsAuthentication.Foundations.FullRecording
public import TlsAuthentication.Foundations.ShapeIndependent
public import TlsAuthentication.Contract
public import TlsAuthentication.Foundations.AnnotateCopy
import all X509
import all Asn1
import all Ber

/-!
# Charging a replay with independent coins to the CA game

The player for an offset may have the service tape and bounded host bytes
fixed in its description. The game still samples fresh enrollment data.
All advice, including these fixed bytes, counts against the original budget.
-/

namespace TlsAuthentication.Foundations
open Targets Composition Experiment Spec.TlsConn

variable {Ω S : Type} {d : Deployment Ω S} {plan : ServicePlan S}
  {en : Enrollment Ω} {q : Resources} {e : Advantages}

public theorem Registered.agree (h : Registered d en) {u v : Ω}
    (hu : d.law.support u) (hv : d.law.support v) (same : en.seed u = en.seed v) :
    d.publicInput u = d.publicInput v ∧ en.book u = en.book v ∧
    d.server.credential (d.initial u) = d.server.credential (d.initial v) := by
  have eq := (h.sampled u hu).symm.trans ((congrArg en.generate same).trans (h.sampled v hv))
  simpa only [Prod.mk.injEq] using eq

public theorem Registered.authorityInput_eq (h : Registered d en) {u v : Ω}
    (hu : d.law.support u) (hv : d.law.support v) (same : en.seed u = en.seed v) :
    authorityInput d.game en.book u = authorityInput d.game en.book v := by
  obtain ⟨pub, ledger, keys⟩ := h.agree hu hv same
  simp only [authorityInput, Deployment.game, pub, ledger, keys]

/-- The two private tapes outside enrollment. They contain no CA data. -/
public abbrev Advice (d : Deployment Ω S) :=
  Bytes × (Fin (d.limits.rounds + 1) → Fin d.limits.bytesPerPart → UInt8)

namespace Authority

@[expose] public def advice (d : Deployment Ω S) (plan : ServicePlan S) (ω : Ω) : Advice d :=
  (serviceTape d plan ω, hostGrid d ω)

/-- A zero-query circuit must copy a candidate on every eligible successful
execution using its fixed advice. No policy decision is needed. -/
@[expose] public def SampledCopies (d : Deployment Ω S) (plan : ServicePlan S)
    (en : Enrollment Ω) (q : Resources) : Prop :=
  ∀ (a : d.Attacker) (i : Nat), i < 16384 → ∀ z : Advice d,
    ∃ player, Oracle.Eligible (q.limits 0) player ∧
    ∀ ω, d.law.support ω → advice d plan ω = z → ¬ Meter.Overrun d q.draws a ω →
      ∀ view, execute (spec d.address) (d.game.sample a ω).input = .done view →
      (Call.connect, Result.ret 1) ∈ view.log →
      ∀ last t b w, Captured (Recorder.instrument Recorder.actual) d.address
        (d.game.sample a ω) view last t b w → i < w.certificate.body.items.length →
          candidateAt w.certificate.body.items i ≠ [] →
          (Oracle.run player (authorityInput d.game en.book ω) (fun _ _ => ((), [])) ()).2.left =
            candidateAt w.certificate.body.items i

/-- The old deterministic simulator implies the independent-tape version. -/
public theorem sampled_of_copies (h : OffsetCopies d en.book q (Recorder.instrument Recorder.actual)) :
    SampledCopies d plan en q := by
  intro a i hi _
  obtain ⟨p, budget, result⟩ := h a i hi
  exact ⟨p, budget, fun ω hw _ ok v run yes s t b w cap lt _ =>
    result ω hw ok v run yes s t b w cap lt⟩

public theorem Forgery.nonempty {ca : Authority} {raw : Bytes} (h : ca.Forgery raw) :
    raw ≠ [] := by
  obtain ⟨_, _, _, _, child, _, _, parsed, _⟩ := h
  rintro rfl
  have empty : Spec.X509.decode [] = none := by rfl
  rw [empty] at parsed
  contradiction

/-- Averaging costs neither a guess of the tape nor a factor for its width. -/
public theorem sampled_bound (registry : Registered d en)
    (coins : IndependentCoins d plan en)
    (ca : AuthorityIntegrity d.game en.book (q.limits 0) e.authority)
    (player : Advice d → Oracle.Player) (eligible : ∀ z, Oracle.Eligible (q.limits 0) (player z))
    (P : Ω → Prop)
    (covers : ∀ ω, d.law.support ω → P ω → (en.book ω).Forgery
      (Oracle.run (player (advice d plan ω)) (authorityInput d.game en.book ω)
        (fun _ _ => ((), [])) ()).2.left) :
    d.law.probability P ≤ e.authority := by
  let Q := fun (z : Advice d) (ω : Ω) => (en.book ω).Forgery
    (Oracle.run (player z) (authorityInput d.game en.book ω) (fun _ _ => ((), [])) ()).2.left
  refine d.law.selection_bound_of_joint (advice d plan) en.seed P Q e.authority covers
    (fun z => ca _ (eligible z)) ?_ ?_
  · intro z a
    rw [d.law.probability_congr (Q := fun ω => en.seed ω = a ∧ advice d plan ω = z)
      (fun _ _ => and_comm), Rat.mul_comm]
    exact coins.seed_grid a z
  · intro z u v hu hv same
    unfold Q
    rw [registry.authorityInput_eq hu hv same, (registry.agree hu hv same).2.1]

/-- The original authorization bound for any complete recorder, given the
charged simulation circuits on just the actual reference driver. -/
public theorem authorization_of_sampled (env : Conditional.Environment d plan en q)
    (copies : SampledCopies d plan en q)
    (ca : AuthorityIntegrity d.game en.book (q.limits 0) e.authority)
    (v : VerifiedImplementation d.address) (r : Recorder) (hr : Recording d r) :
    d.game.AuthorizationBound r (budget d v plan q e) := by
  have full := Recorder.actual_recording d env.clock env.framing
  apply (d.game.authorization_bound_independent full.all hr.all _).mp
  intro attack
  let P := fun (i : Nat) (ω : Ω) => ¬ Meter.Overrun d q.draws attack ω ∧
    ∃ view, execute (spec d.address) (d.game.sample attack ω).input = .done view ∧
      (Call.connect, Result.ret 1) ∈ view.log ∧
      ∃ last t b w, Captured (Recorder.instrument Recorder.actual) d.address
        (d.game.sample attack ω) view last t b w ∧ i < w.certificate.body.items.length ∧
        (en.book ω).Forgery (candidateAt w.certificate.body.items i)
  have each (i : Nat) (lt : i < 16384) : d.law.probability (P i) ≤ e.authority := by
    let picked := copies attack i lt
    let player := fun z => Classical.choose (picked z)
    have works := fun z => Classical.choose_spec (picked z)
    refine sampled_bound (q := q) (e := e) env.registry env.coins ca player
      (fun z => (works z).1) (P i) ?_
    rintro ω hw ⟨within, view, done, yes, last, t, b, w, cap, pos, forged⟩
    rw [(works _).2 ω hw rfl within view done yes last t b w cap pos forged.nonempty]
    exact forged
  have upper : d.law.probability (fun ω => ∃ i, i < 16384 ∧ P i ω) ≤ e.issuance :=
    d.law.union_bound 16384 P e.authority each
  refine Rat.le_trans (d.law.probability_le_add ?_)
    (Rat.le_trans (Rat.add_le_add_right.mpr upper)
      (Rat.add_le_add_left.mpr (Conditional.le_worst d (Meter.Overrun d q.draws) attack)))
  rintro ω hw within ⟨view, done, yes, _, last, t, b, w, cap, denied⟩
  obtain ⟨raw, ⟨_, i, lt, eq⟩, forged⟩ :=
    captured_forgery env.trust env.clock hw cap denied
  have size := Recorder.captured_cap (Recorder.actual_advances _ _) done cap
  exact ⟨i, Nat.lt_of_lt_of_le lt size, within, view, done, yes, last, t, b, w,
    cap, lt, eq.symm ▸ forged⟩

end Authority
end TlsAuthentication.Foundations
