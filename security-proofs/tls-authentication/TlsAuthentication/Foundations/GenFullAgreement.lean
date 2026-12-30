module

public import TlsAuthentication.Foundations.GenFullMove
public import TlsAuthentication.Foundations.GenFullReduction

/-!
# Session comparison for arbitrary setup costs

The supported positive observations are the ones that contain both
actual blocks whenever a retry needs a fresh share. Their transport is
proved from the deployment. Circuit size, hash and channel constructions
are still required separately.
-/

namespace TlsAuthentication.Foundations.Generator.Machine
open Targets Composition Experiment Spec.TlsConn

variable {Ω S : Type} {d : Deployment Ω S} {plan : ServicePlan S} {en : Enrollment Ω}
  {q : Resources} {a : d.Attacker} {k depth base : Nat} {e : Advantages}
  {ε : Rat} {r : Recorder}

public theorem compare_all_draws (env : Conditional.Environment d plan en q)
    (gen : GeneratorSecurity d plan en q.generator ε)
    (paid : Affordable q depth base)
    (easy : ¬ FullHard d plan en q a k depth base) :
    d.law.probability (ServiceMass.Required d q a) ≤
      (Origins.SessionProduct.law d.law q k).probability (FullJoined d plan en q a) + ε :=
  compare_full env gen paid easy (move_full env a)

public theorem session_all_draws (env : Conditional.Environment d plan en q)
    (errors : e.Nonnegative)
    (gen : GeneratorSecurity d plan en q.generator e.generator)
    (hash : TranscriptHashSecurity (q.limits 1) e.hash)
    (exchange : KeyExchangeSecurity (q.limits 0) e.exchange)
    (schedule : KeyScheduleSecurity (q.limits 16) e.schedule)
    (finished : FinishedSecurity (q.limits 1) e.finished)
    (record : RecordSecurity q.records e.record)
    (v : VerifiedImplementation d.address) (hr : Recording d r)
    (read : ∀ a, FullRead env a e) :
    d.game.SessionBound r (budget d v plan q e) :=
  session_full env errors gen hash exchange schedule finished record v hr (move_full env) read

end TlsAuthentication.Foundations.Generator.Machine
