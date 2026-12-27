module

public import TlsAuthentication.Foundations.PathLedger
public import TlsAuthentication.Foundations.FiniteUnion
public import TlsAuthentication.Foundations.Capture
public import TlsAuthentication.Assembly

/-!
# Charging a single offset guess to the actual CA game

The only circuit condition here concerns copying bytes. It does not require
the circuit to recognize an unissued message, select a successful offset,
know a signing key, or distinguish forgery from authorization.
-/

namespace TlsAuthentication.Foundations.Authority
open Targets Composition Experiment Spec.TlsConn

variable {Ω S A : Type} {g : Game Ω S A} {books : Ω → Authority}
  {r : Recorder} {a : A} {ω : Ω} {view : Observation} {last : State}
  {t : Trace} {b : Wire} {w : Flight}

/-- The validation time follows from this capture's actual clock read.
No hypothesis about completeness or uniqueness of recording is needed. -/
public theorem captured_forgery (trust : TrustPolicy g books) (clock : g.Clock)
    (hw : g.law.support ω) (canonical : (books ω).Canonical)
    (cap : Captured r g.address (g.sample a ω) view last t b w)
    (denied : ¬ (g.publicInput ω).Allows (g.publicInput ω).cfg.host w.key) :
    ∃ raw, AtOffset w.certificate.body.items raw ∧ (books ω).Forgery raw := by
  have time := g.validation_time r clock a ω view last t b w hw cap
  obtain ⟨_, _, _, _, _, _, checked, _⟩ := cap
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, accepted, _⟩ := checked
  rw [time] at accepted
  exact (authorized_or_forgery trust hw canonical accepted).resolve_left denied

variable (d : Deployment Ω S) (book : Ω → Authority) (q : Resources) (rec : Recorder)

/-- A fixed, eligible zero-query circuit for each network program and
offset. The body limit is the one used by the driver's splitMessage.
The same circuit must work across the entire supported experiment outside
the metering exception, even on captured flights whose grants are valid. -/
@[expose] public def OffsetCircuits : Prop :=
  ∀ (attack : d.Attacker) (i : Nat), i < 16384 →
    ∃ player, Oracle.Eligible (q.limits 0) player ∧
    ∀ ω, d.law.support ω → ¬ Meter.Overrun d q.draws attack ω →
      ∀ view, execute (spec d.address) (d.game.sample attack ω).input = .done view →
      (Call.connect, Result.ret 1) ∈ view.log →
      ∀ last t b w, Captured rec d.address (d.game.sample attack ω) view last t b w →
        w.certificate.body.items.length ≤ 16384 ∧
        (i < w.certificate.body.items.length →
          (Oracle.run player (authorityInput d.game book ω) (fun _ _ => ((), [])) ()).2.left =
            candidateAt w.certificate.body.items i)

variable {d book q rec} {e : Advantages}

/-- Quantitative reduction with the original calibration. The finite union
is over offsets selected before sampling. The overrun is paid once. -/
public theorem authorization_of_circuits (clock : d.game.Clock)
    (trust : TrustPolicy d.game book)
    (canonical : ∀ ω, d.law.support ω → (book ω).Canonical)
    (circuits : OffsetCircuits d book q rec)
    (ca : AuthorityIntegrity d.game book (q.limits 0) e.authority)
    (v : VerifiedImplementation d.address) (plan : ServicePlan S) :
    d.game.AuthorizationBound rec (budget d v plan q e) := by
  intro attack
  let P := fun (i : Nat) (ω : Ω) => ¬ Meter.Overrun d q.draws attack ω ∧
    ∃ view, execute (spec d.address) (d.game.sample attack ω).input = .done view ∧
      (Call.connect, Result.ret 1) ∈ view.log ∧
      ∃ last t b w, Captured rec d.address (d.game.sample attack ω) view last t b w ∧
        i < w.certificate.body.items.length ∧
        (book ω).Forgery (candidateAt w.certificate.body.items i)
  have each (i : Nat) (lt : i < 16384) : d.law.probability (P i) ≤ e.authority := by
    obtain ⟨player, eligible, reads⟩ := circuits attack i lt
    refine Rat.le_trans ?_ (ca player eligible)
    have h := d.law.probability_le_add (P := P i)
      (Q := fun ω => (book ω).Forgery
        (Oracle.run player (authorityInput d.game book ω) (fun _ _ => ((), [])) ()).2.left)
      (Bad := fun _ => False) (by
        rintro ω hw _ ⟨within, view, done, yes, last, t, b, w, cap, pos, forged⟩
        rw [(reads ω hw within view done yes last t b w cap).2 pos]
        exact forged)
    rw [d.law.probability_false, Rat.add_zero] at h
    exact h
  have all := d.law.union_bound 16384 P e.authority each
  have upper : d.law.probability (fun ω => ∃ i, i < 16384 ∧ P i ω) ≤ e.issuance := all
  refine Rat.le_trans (d.law.probability_le_add ?_)
    (Rat.le_trans (Rat.add_le_add_right.mpr upper)
      (Rat.add_le_add_left.mpr (Conditional.le_worst d (Meter.Overrun d q.draws) attack)))
  rintro ω hw within ⟨view, done, yes, _, last, t, b, w, cap, denied⟩
  obtain ⟨raw, ⟨_, i, lt, eq⟩, forged⟩ :=
    captured_forgery trust clock hw (canonical ω hw) cap denied
  obtain ⟨_, _, reads⟩ := circuits attack 0 (by decide)
  have size := (reads ω hw within view done yes last t b w cap).1
  exact ⟨i, Nat.lt_of_lt_of_le lt size, within, view, done, yes, last, t, b, w,
    cap, lt, eq.symm ▸ forged⟩

end TlsAuthentication.Foundations.Authority
