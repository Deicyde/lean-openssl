module

public import TlsAuthentication.Foundations.SampledAuthority
public import TlsAuthentication.Foundations.Extract

/-!
# Reduction from delivery of the certificate body to CA authorization

A single replay produces the body, possibly padded. The field location
and count wiring are compiled separately and cost at most 54 additional
description bits. The replay is independent of both the offset and the
identity of every authority that might be consulted during path checking.
-/

namespace TlsAuthentication.Foundations.Authority
open Targets Composition Experiment Spec.TlsConn

variable {Ω S : Type} {d : Deployment Ω S} {plan : ServicePlan S}
  {en : Enrollment Ω} {q : Resources} {e : Advantages}

@[expose] public def BodyReplay (d : Deployment Ω S) (plan : ServicePlan S)
    (en : Enrollment Ω) (q : Resources) : Prop :=
  ∀ (a : d.Attacker) (z : Advice d), ∃ replay : Extract.Replay,
    replay.size + 54 ≤ q.work ∧
    ∀ ω, d.law.support ω → advice d plan ω = z → ¬ Meter.Overrun d q.draws a ω →
      ∀ view, execute (spec d.address) (d.game.sample a ω).input = .done view →
      (Call.connect, Result.ret 1) ∈ view.log →
      ∀ last t b w, Captured (Recorder.instrument Recorder.actual) d.address
        (d.game.sample a ω) view last t b w →
          w.certificate.body.items <+: replay.bytes (authorityInput d.game en.book ω)

public theorem copies_of_body (input : BodyReplay d plan en q) : SampledCopies d plan en q := by
  intro a i _ z
  obtain ⟨replay, fit, prefixOK⟩ := input a z
  refine ⟨replay.player i, replay.eligible_of_size i fit, ?_⟩
  intro ω hw fixed within view run yes last t b w cap _ valid
  exact replay.correct_of_nonempty i _ (prefixOK ω hw fixed within view run yes last t b w cap) valid

public theorem authorization_of_body (env : Conditional.Environment d plan en q)
    (input : BodyReplay d plan en q)
    (ca : AuthorityIntegrity d.game en.book (q.limits 0) e.authority)
    (v : VerifiedImplementation d.address) (r : Recorder) (hr : Recording d r) :
    d.game.AuthorizationBound r (budget d v plan q e) :=
  authorization_of_sampled env (copies_of_body input) ca v r hr

end TlsAuthentication.Foundations.Authority
