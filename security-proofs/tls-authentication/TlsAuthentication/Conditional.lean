module

public import TlsAuthentication.Cuts

/-!
# Open reductions for the calibrated first-connect theorem

Four construction tasks remain open. Signing and transcript binding
use separate cases before falling back to the shared construction. All transfers
to arbitrary complete and faithful recorders are checked separately.
The checked root separately proves server provenance and client recording.
The two headline corollaries here inherit the outstanding admissions.
No witness for `Realizable` is postulated or inferred.
-/

namespace TlsAuthentication.Conditional
open Targets Foundations Spec.TlsConn

variable {Ω S : Type}
attribute [local irreducible] Game.HostUse

variable (d : Deployment Ω S) (plan : ServicePlan S) (en : Enrollment Ω)
  (v : VerifiedImplementation d.address) (q : Resources) (e : Advantages)

set_option warningAsError false in
/-- Extract an unissued, correctly signed TBS from a chain or use its issuer's
policy to justify the independent grant. Account for path length and aliases. -/
public theorem authorization
    (env : Environment d plan en q)
    (hCA : AuthorityIntegrity d.game en.book (q.limits 0) e.authority)
    (hErrors : e.Nonnegative) (r : Recorder) (hr : Recording d r) :
    d.game.AuthorizationBound r (budget d v plan q e) := by
  rcases Authority.Exact.authorization_or_excess env hCA hErrors v hr with
    ok | ⟨a,z,i,excess⟩
  · exact ok
  obtain ⟨expensive,nonlocalBytes,noCode⟩ := excess.cost env
  have misses := excess.missed
  rcases Authority.Cut.authorization_or_large env v hr e with ok | ⟨b,w,large⟩
  · exact ok
  have unexplained := large.no_mix env hCA
  have missingField := large.outside_fields env hCA
  have missingPlayer := large.escape env hCA
  sorry

set_option warningAsError false in
private theorem signing_work (env : Environment d plan en q) :
    Signatures.Residual d plan en q (Recorder.instrument Recorder.actual) e.signature := by
  intro positive small a z cost mass
  by_cases exposed : Signatures.Order.Registers.Exposed d plan q
      (Recorder.instrument Recorder.actual) a z
  · exact Signatures.Order.Registers.covers env.cost exposed
  by_cases split : ∃ i, i < q.endpoint ∧
      Signatures.Order.Switch.Split d plan q (Recorder.instrument Recorder.actual) a z i
  · obtain ⟨_,hi,pair⟩ := split
    exact Signatures.Order.Switch.covers env.cost hi pair
  by_cases literal : Signatures.Order.Synthesis.ConstantAt d plan q a z a.val.length
  · exact Signatures.Order.Synthesis.literal_covers env literal
  by_cases fits : Signatures.Order.Synthesis.work d plan q a z ≤ q.work
  · exact Signatures.Order.Synthesis.covers env fits
  by_cases code : Signatures.Order.Compiled d plan q a z
  · exact code.actual_covers env
  sorry

/-- Simulate every slot with the multi-key signing/disclosure oracle. Extract
a fresh message with the original verifier, including its randomized checks. -/
public theorem signature
    (env : Environment d plan en q)
    (hSignature : SignatureSecurity d.game plan.signCoins plan.slots
      (q.limits d.limits.rounds) e.signature)
    (r : Recorder) (hr : Recording d r) :
    d.game.SignatureBound r (budget d v plan q e) := by
  apply Signatures.Credit.signature env v hr
  intro a
  rcases Signatures.Credit.need_or_cell env hSignature a false with ok | ⟨z,big⟩
  · exact ok
  exact (big.full.noPlayer (signing_work d plan en q e env big.full.positive
    big.full.nontrivial a z big.full.staticCost big.full.rows)).elim

set_option warningAsError false in
/-- Include omitted ordinary ServerHello bytes and retry re-encoding. The
SignatureBound task itself only covers flights that already bind, so this
reduction must also handle fresh signatures on the client's actual input. -/
public theorem transcript
    (env : Environment d plan en q)
    (hErrors : e.Nonnegative)
    (hGenerator : GeneratorSecurity d plan en q.generator e.generator)
    (hSignature : SignatureSecurity d.game plan.signCoins plan.slots
      (q.limits d.limits.rounds) e.signature)
    (hHash : TranscriptHashSecurity (q.limits 1) e.hash)
    (r : Recorder) (hr : Recording d r)
    (hPKI : d.game.AuthorizationBound r (budget d v plan q e)) :
    d.game.TranscriptBound r (budget d v plan q e) := by
  apply Signatures.Credit.transcript env hPKI hr
  · intro a
    rcases Signatures.Credit.need_or_cell env hSignature a true with ok | ⟨z,big⟩
    · exact ok
    exact (big.full.noPlayer (signing_work d plan en q e env big.full.positive
      big.full.nontrivial a z big.full.staticCost big.full.rows)).elim
  rcases Origins.TranscriptReplay.omission_or_excess (e := e) env hGenerator hHash with
    older | ⟨a,excess⟩
  · exact older
  have noTest : ¬ DigestTest d plan en q e a
      (Generator.Dictionary.Hit d q a Origins.SignedOmission) :=
    fun t => Rat.not_le.mpr excess.mass (t.bound env hGenerator hHash (fun _ _ h => .inl h))
  have misses := Origins.Readout.uncovered env hGenerator hHash excess
  have allCells := Origins.DigestJoint.uncovered (e := e) (a := a) env hGenerator hHash
    (fun _ _ h => .inl h) excess.mass
  sorry

set_option warningAsError false in
/-- A previous signature on the message alone does not identify a peer. Show
that the rest of the same flight is authentic, exclude a second peer and pay
for all games, guesses, replays and failed verification attempts. -/
public theorem session
    (env : Environment d plan en q)
    (hErrors : e.Nonnegative)
    (hGenerator : GeneratorSecurity d plan en q.generator e.generator)
    (hHash : TranscriptHashSecurity (q.limits 1) e.hash)
    (hExchange : KeyExchangeSecurity (q.limits 0) e.exchange)
    (hSchedule : KeyScheduleSecurity (q.limits 16) e.schedule)
    (hFinished : FinishedSecurity (q.limits 1) e.finished)
    (hRecord : RecordSecurity q.records e.record)
    (r : Recorder) (hr : Recording d r) :
    d.game.SessionBound r (budget d v plan q e) := by
  rcases Origins.SessionCut.session_or_excess env hErrors hGenerator hHash hExchange hSchedule
    hFinished hRecord v hr with ok | ⟨a,excess,cut,j,part⟩
  · exact ok
  have noSwitch := excess.noSwitch
  have noTest : ¬ LinkTest d plan en q e a j :=
    fun t => Rat.not_le.mpr part.high (t.bound env hGenerator hHash)
  have unlisted := part.independent env.cost.size.sessions.1
  have joint := cut.high
  sorry

private theorem pending : Remaining d plan en v q e :=
  ⟨origins d plan, recording d, authorization d plan en v q e,
    signature d plan en v q e, transcript d plan en v q e, session d plan en v q e⟩

/-- Calibrated risk for the original reference and its supplied implementation.
This corollary depends on the four open tasks. -/
public theorem axiom_tls_authentication_risk
    (env : Environment d plan en q) (games : Primitives d plan en q e)
    (small : (budget d v plan q e).total ≤ maxRisk) :
    ∃ r : Recorder, Security d v r (budget d v plan q e) ∧
      ∀ a, d.game.strongRisk v.impl r a ≤ maxRisk :=
  risk_from_six (pending d plan en v q e) env games small

/-- An input certificate is required for the very same deployment, sampler,
implementation, resource vector and relay. Four tasks remain open. -/
public theorem axiom_tls_server_authentication (relay : d.Attacker)
    (h : Instance d plan en v q e relay) :
    ∃ r : Recorder, Assurance d v r relay (budget d v plan q e) :=
  full_from_six (pending d plan en v q e) h

/-- Closing the remaining reductions would still leave an explicit existence goal.
No global instance or independent binary-equivalence claim is admitted here. -/
public theorem complete_if_realizable (witness : Realizable d plan en v) :
    Complete d plan en v :=
  complete_of_proofs witness (pending d plan en v)

end TlsAuthentication.Conditional
