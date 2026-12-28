module

public import TlsAuthentication.Foundations.OriginsSession
public import TlsAuthentication.Foundations.SignatureBound
public import TlsAuthentication.Foundations.CaptureBinding
public import TlsAuthentication.Foundations.CaptureEvents

/-!
# An accepted final ServerHello with the reserved random

The identity below is a classification of a captured execution. It makes
no assertion that an active network chooses independent server randoms.
The residual event involves an actual earlier signing operation, with
the exact message compared by the client, outside the metering exception.
-/

namespace TlsAuthentication.Foundations.Origins
open Targets Composition Experiment Spec.TlsConn

variable {Ω S : Type} {d : Deployment Ω S} {plan : ServicePlan S}
  {r : Recorder} {q : Resources} {e : Advantages} {v : VerifiedImplementation d.address}

@[expose] public def SignedOmission (p : PublicInput) (h : History) (_ : State)
    (b : Wire) (w : Flight) : Prop :=
  b.sentinel = true ∧ p.Allows p.cfg.host w.key ∧
    ∃ op peer c, Signed h op peer c ∧ op.key = w.key ∧
      c.signedBytes peer.beforeFinished.suite = signedBytes w

@[expose] public def OmissionEstimate (d : Deployment Ω S) (rec : Recorder)
    (q : Resources) (e : Advantages) : Prop :=
  ∀ a, d.law.probability (fun ω => ¬ Meter.Overrun d q.draws a ω ∧
    d.game.AtFlight rec a SignedOmission ω) ≤ e.generator + 2 * e.hash

private theorem sum (p s g h x : Rat) :
    ((g + 2 * h) + (s + x)) + (p + x) = p + s + g + 2 * h + 2 * x := by
  rw [show (2 : Rat) = 1 + 1 by decide +kernel, Rat.add_mul, Rat.add_mul, Rat.one_mul, Rat.one_mul]
  ac_rfl

/-- Split off unapproved keys and new messages with the *actual* verifier.
The same two overrun charges as in the specified price suffice. -/
public theorem transcript_of_new (server : HonestServer d.game plan)
    (pki : d.game.AuthorizationBound r (budget d v plan q e))
    (newBound : ∀ a, d.law.probability (fun ω => Meter.Overrun d q.draws a ω ∨
      d.game.AtFlight r a (fun p h _ _ w => p.Allows p.cfg.host w.key ∧ ¬ Prior h w) ω) ≤
        e.signature + worst d (Meter.Overrun d q.draws))
    (older : OmissionEstimate d r q e) :
    d.game.TranscriptBound r (budget d v plan q e) := by
  apply (d.game.transcript_bound_iff r _).mpr
  intro a
  let allowed := d.game.AtFlight r a fun p _ _ b w =>
    b.sentinel = true ∧ p.Allows p.cfg.host w.key
  have rest : d.law.probability allowed ≤
      (e.generator + 2 * e.hash) + (e.signature + worst d (Meter.Overrun d q.draws)) := by
    refine Rat.le_trans (d.law.probability_le_add ?_)
      (Rat.le_trans (Rat.add_le_add_right.mpr (older a))
        (Rat.add_le_add_left.mpr (newBound a)))
    rintro ω hw good ⟨view, run, ok, fresh, last, t, b, w, cap, flag, grant⟩
    have prior : Prior (d.game.log a ω view) w := by
      apply Classical.byContradiction
      intro no
      exact good (.inr ⟨view, run, ok, fresh, last, t, b, w, cap, grant, no⟩)
    obtain ⟨op, peer, c, _, signed, key, msg⟩ := (prior_iff server a hw view w).mp prior
    exact ⟨fun bad => good (.inl bad), view, run, ok, fresh, last, t, b, w, cap, flag,
      grant, op, peer, c, signed, key, signed.input.symm.trans msg⟩
  change _ ≤ e.issuance + e.signature + e.generator + 2 * e.hash +
    2 * worst d (Meter.Overrun d q.draws)
  rw [← sum]
  refine Rat.le_trans (d.law.probability_le_add ?_)
    (Rat.le_trans (Rat.add_le_add_right.mpr rest) (Rat.add_le_add_left.mpr (pki a)))
  rintro ω _ trusted ⟨view, run, ok, fresh, last, t, b, w, cap, flag⟩
  refine ⟨view, run, ok, fresh, last, t, b, w, cap, flag, ?_⟩
  exact Classical.byContradiction fun denied =>
    trusted ⟨view, run, ok, fresh, last, t, b, w, cap, denied⟩

/-- Specialization to a pointwise simulation by a single player. -/
public theorem transcript_bound (server : HonestServer d.game plan)
    (pki : d.game.AuthorizationBound r (budget d v plan q e))
    (sim : Signatures.Simulation d plan q r)
    (game : SignatureSecurity d.game plan.signCoins plan.slots
      (q.limits d.limits.rounds) e.signature)
    (older : OmissionEstimate d r q e) :
    d.game.TranscriptBound r (budget d v plan q e) :=
  transcript_of_new server pki (Signatures.new_or_overrun (e := e) sim game) older

end TlsAuthentication.Foundations.Origins
