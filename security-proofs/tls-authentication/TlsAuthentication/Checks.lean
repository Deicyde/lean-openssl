module

public meta import Lean.Elab.Command
public meta import Lean.Util.CollectAxioms
import TlsAuthentication
import TlsAuthentication.CompositionChecks
import all tls.Wire.Presentation
import all tls.Messages.Session
import all tls.KeySchedule

/-! # Regression checks for the public interface -/

open Spec.TlsConn Spec.Tlsext Spec.Tlsext.Presentation TlsAuthentication

-- The expected Finished fits the wire field and is accepted for every session.
example (s : Session) : ∃ msg : Handshake, msg.msg_type = HandshakeType.finished ∧
    verifyServerFinished s msg = .ok (s.record msg) := by
  have fits : (expectedFinished s).length ≤ 2^24 - 1 := by
    rw [expectedFinished, Vector.length_toList]
    exact Nat.le_of_lt (Nat.lt_of_lt_of_le s.serverHandshakeSecret.suite.hashLen_lt (by decide))
  exact ⟨⟨HandshakeType.finished, opaqueOf (expectedFinished s) ⟨Nat.zero_le _, fits⟩⟩,
    rfl, finished_iff.mpr ⟨rfl, rfl⟩⟩

-- A wrong body can never lead to a successful session, even one chosen by the caller.
example (s : Session) (msg : Handshake) (wrong : msg.body.items ≠ expectedFinished s) :
    ¬ ∃ after, verifyServerFinished s msg = .ok after := by
  rintro ⟨_, h⟩
  exact wrong (finished_iff.mp h).1

-- A receive cannot consume a message with the wrong tag.
example (xs ys : Trace) (m : Incoming) (wrong : m.msg_type ≠ HandshakeType.finished) :
    ¬ Runs (ClientComp.receive [HandshakeType.finished]) xs m ys := by
  intro h
  exact wrong (List.mem_singleton.mp (Runs.receive_iff.mp h).1)

-- A session with the encrypted transcript erased cannot satisfy the strengthened claim.
example (s : Session) (t xs : Trace) : ¬ PostHello {s with serverMessages := []} t xs := by
  intro h
  cases h.first_message

-- The environment gets no further call after a successful connect. Later server sends
-- cannot be backdated into the accepted history by a continuation.
example (before later : List Experiment.ServerSend) :
    Composition.Branch
      ((Experiment.Schedule.issue before .connect (fun _ =>
        .issue later .connect (fun _ => .stop))).plan [])
      [(Call.connect, Result.ret 1)] (some before) := by
  apply Composition.Branch.ask
  exact Composition.Branch.stop

-- No freshness predicate, server log, or assumed successful handshake trace is
-- needed to recover a reported leaf from the original API's successful return.
example {address : Vector UInt8 4} {x : Experiment.Sample} {v : Experiment.Observation}
    (run : Composition.execute (spec address) x.input = .done v)
    (success : (Call.connect, Result.ret 1) ∈ v.log) :
    ∃ key, Experiment.ReportedKey v.events key := by
  have branch := (Composition.execute_iff.mp run).1
  obtain ⟨sent, accepted⟩ := (Experiment.acceptance_iff (p := x.schedule) (past := []) branch).mpr success
  obtain ⟨last, w, reached, _, evidence⟩ := Experiment.accepted_evidence run accepted
  obtain ⟨_, _, _, events⟩ := reached
  rw [← events]
  exact ⟨w.key, evidence.reported⟩

-- Keep the public results free of proof holes and additional trust assumptions.
run_cmd do
  let env ← Lean.getEnv
  for declaration in [`TlsAuthentication.Conditional.recording,
      `TlsAuthentication.Conditional.authorization,
      `TlsAuthentication.Conditional.signature,
      `TlsAuthentication.Conditional.transcript,
      `TlsAuthentication.Conditional.session,
      `TlsAuthentication.Conditional.axiom_tls_server_authentication,
      `TlsAuthentication.Conditional.complete_if_realizable] do
    if env.contains declaration then
      throwError "The checked root imported the open proof module ({declaration})."
  for name in [``authentication_checks_required, ``Flight.Checked.rsa, ``Flight.Checked.installed,
      ``certificate_binding, ``Runs.signature_checked, ``Runs.rsa_signature_checked,
      ``finished_iff, ``Runs.bind_iff, ``Flight.transcripts, ``handshake_driver_suffix,
      ``authentication_with_transcript, ``PostHello.first_message, ``Runs.initial_session,
      ``extensions_recorded, ``request_recorded, ``connect_success,
      ``Composition.run_iff, ``Composition.execute_iff, ``Composition.compose,
      ``Composition.probability_eq, ``Composition.probability_le,
      ``Composition.Law.probability_bounds, ``Composition.Law.exists_support,
      ``Experiment.first_success, ``Experiment.acceptance_iff, ``Experiment.spec_acceptance,
      ``Experiment.accepted_reference, ``Experiment.failure_iff_no_partner,
      ``Experiment.empty_history, ``Experiment.risk_eq, ``Experiment.risk_le,
      ``Experiment.Aligned.agree, ``Experiment.partner_of_aligned,
      ``Experiment.rsa_new_message, ``Experiment.failure_cases, ``Experiment.risk_bound,
      ``Flight.Checked.reported, ``Bridge.resume_segment, ``Bridge.Segment.installs,
      ``Bridge.segment_good, ``Bridge.drain_good, ``Bridge.receive_records_good,
      ``Bridge.continue_good, ``Bridge.safe_step, ``Bridge.plays_safe,
      ``Experiment.ReferenceEnd.evidence, ``Experiment.accepted_evidence,
      ``Experiment.covered_accepted_evidence, ``Experiment.missingFlight_impossible,
      ``Experiment.missingFlight_zero, ``Experiment.risk_bound_four,
      ``Experiment.risk_bound_covered,
      ``Targets.Game.FullSpec, ``Targets.Game.Clock, ``Targets.Game.HostUse,
      ``Foundations.Deployment.game, ``Foundations.Registered, ``Foundations.IndependentCoins,
      ``Foundations.TrustPolicy, ``Foundations.HonestServer, ``Foundations.EndpointSize,
      ``Foundations.Advantages.Nonnegative, ``Foundations.GeneratorSecurity,
      ``Foundations.AuthorityIntegrity, ``Foundations.SignatureSecurity,
      ``Foundations.TranscriptHashSecurity, ``Foundations.KeyExchangeSecurity,
      ``Foundations.KeyScheduleSecurity, ``Foundations.FinishedSecurity,
      ``Foundations.RecordSecurity, ``Foundations.Interoperates, ``Foundations.Recording,
      ``Foundations.Model, ``Foundations.Reductions, ``Foundations.Security, ``Foundations.budget,
      ``Foundations.RandomizedEnrollment, ``Foundations.RandomizedEnrollment.covering_size,
      ``Foundations.RandomizedEnrollment.no_fixed_service,
      ``Foundations.RandomizedEnrollment.no_fixed_root,
      ``Foundations.RandomizedEnrollment.no_constant_directory,
      ``Foundations.Authority.accepts_of_path, ``Foundations.Authority.forgery_of_path,
      ``Foundations.Signatures.accepts_of_evidence, ``Foundations.FramingSafe,
      ``Foundations.Framing.standard_size, ``Foundations.Framing.wrapped_profile,
      ``Foundations.Framing.initial_frame, ``Foundations.Adequate, ``Foundations.packet_capacity,
      ``Foundations.branch_capacity, ``Foundations.observed_feed_capacity, ``Foundations.host_law,
      ``Foundations.adversary_class, ``Foundations.bounded, ``Foundations.HonestServer.serverLocal,
      ``Foundations.HonestServer.projection, ``Foundations.Resources.excludes_old_volume,
      ``Foundations.Resources.records_work_independent, ``Foundations.Assurance,
      ``Foundations.Channel.authenticated_of_unprotect,
      ``Conditional.strong_bound, ``Conditional.refinement, ``Conditional.assemble,
      ``Conditional.delivery_loss, ``Conditional.compose, ``Conditional.covered_success,
      ``Conditional.assure, ``Conditional.model_of_origins, ``Conditional.Instance.connect,
      ``Conditional.risk_from_six, ``Conditional.full_from_six, ``Conditional.complete_of_proofs,
      ``Conditional.Complete.shared, ``Conditional.Realizable, ``Conditional.Complete,
      ``Calibration.dimensions, ``Calibration.feasible_arithmetic,
      ``Calibration.rejects_weak_coverage,
      ``Witness.bytes_uniform, ``Witness.product, ``Witness.concat_uniform,
      ``Witness.grid_law, ``Witness.small_fiber, ``Witness.small_fiber_drop,
      ``Witness.sign_exists, ``Witness.sign_valid, ``Witness.sign_valid_draws,
      ``Witness.sign_certificate, ``Witness.Relay.eligible, ``Witness.Relay.delivered,
      ``Witness.Relay.delivered_empty, ``Witness.Relay.delivered_silent,
      ``Witness.Site.support, ``Witness.Site.populated, ``Witness.Site.independent,
      ``Witness.Site.clock, ``Witness.Site.hostLaw, ``Witness.Site.framing,
      ``Witness.Site.registered, ``Witness.Site.randomized, ``Witness.Site.trust,
      ``Witness.Site.root_separates, ``Witness.Site.direct_not_realizable,
      ``Witness.Site.select_separates, ``Witness.Site.select_inventory,
      ``Witness.Site.select_randomized, ``Witness.Site.honest, ``Witness.Site.adequate,
      ``Witness.Site.environment, ``Witness.Site.small, ``Witness.Site.raw_probability,
      ``Witness.Site.interoperates_of_honest, ``Witness.Site.instance_of_checks,
      ``Witness.Site.realizable_of_checks, ``Witness.Site.shared_run_of_checks,
      ``Witness.Scope.excludes_witness,
      ``Witness.Scope.same_implementation,
      ``Witness.Scope.coverage_eq,
      ``Witness.Site.Ledger.revoked_counterpart,
      ``Witness.Site.Ledger.only_trust_changes,
      ``Witness.Site.Issuance.selected,
      ``Witness.Site.KeySampling.roots_of_primary,
      ``Witness.Site.KeySampling.service,
      ``Witness.Site.reserved_probability,
      ``Witness.Site.setup_ok,
      ``Witness.Site.losses_iff,
      ``Witness.Site.Direct.selected,
      ``Witness.Site.Direct.lengths,
      ``Witness.Site.Direct.games_iff,
      ``Witness.Site.Direct.universal_iff,
      ``Witness.Site.Direct.realizable,
      ``Witness.Site.Direct.non_game_fields,
      ``Witness.Site.Direct.shared_without_games,
      ``Witness.Site.Direct.instance_iff_eight,
      ``Witness.Site.Direct.realizable_from_templates,
      ``Witness.Site.Issuance.info_valid,
      ``Witness.Site.Issuance.der_width,
      ``Witness.Site.Example.checks,
      ``Witness.Site.Example.identity,
      ``Witness.Site.Example.widths,
      ``Witness.Site.Example.enrollment_exists,
      ``Witness.Site.Example.realizable,
      ``Witness.Site.Example.revoked_site,
      ``Witness.Site.Handshake.connects,
      ``Witness.Site.Handshake.second,
      ``Witness.Site.Handshake.four_calls,
      ``Witness.Site.Handshake.delivered,
      ``Witness.Site.Handshake.positive_delivery,
      ``Witness.Site.Direct.accepts_signature,
      ``Witness.Site.Direct.accepts_finished,
      ``Witness.Site.Direct.client_finished_exists,
      ``Witness.Site.Direct.encoded,
      ``Witness.Site.Direct.signing_transcript,
      ``Witness.Site.Direct.transcript_before_finished,
      ``Witness.Site.Direct.accepts_suffix,
      ``Witness.Site.Direct.accepts_handshake,
      ``Witness.Site.Direct.empty_extensions,
      ``Witness.Site.Direct.accepts_response,
      ``Witness.Site.Example.client_agrees,
      ``Witness.Site.Example.server_hello_ok,
      ``Witness.Site.Example.build_binding,
      ``Witness.Site.Example.hello_agreement,
      ``Witness.Site.Example.protocol_of_build,
      ``Witness.Site.Example.accepts_emitted,
      ``Witness.Site.Example.build_two,
      ``Witness.Site.Example.path,
      ``Witness.Site.Example.check_message,
      ``Witness.Site.Example.certificate_accepts,
      ``Witness.Site.Handshake.host_tail,
      ``Witness.Site.Handshake.server_tail,
      ``Witness.Site.Example.protocol_acceptance,
      ``Witness.Site.Handshake.sound,
      ``Witness.Site.Handshake.active_of_accepted,
      ``Witness.Site.Handshake.first_of_accepted,
      ``Witness.Site.Handshake.steps_of_all,
      ``Witness.Site.Example.cert_decoded,
      ``Witness.Site.Example.selected_offer,
      ``Witness.Site.Example.hello_format,
      ``Witness.Site.Example.front_sizes,
      ``Witness.Site.Example.enrolled,
      ``Witness.Site.Example.negotiated,
      ``Witness.Site.Example.front_ready,
      ``Witness.Site.Example.noRetry,
      ``Witness.Site.SampleRun.separated,
      ``Witness.Site.SampleRun.supported,
      ``Witness.Site.SampleRun.ordinary,
      ``Witness.Site.SampleRun.extend,
      ``Witness.Site.SampleRun.facts,
      ``Witness.Site.SampleRun.accepted_family,
      ``Witness.Site.SampleRun.positive,
      ``Witness.Site.Example.accepts_wire,
      ``Witness.Site.Direct.opens_sealed,
      ``Witness.Site.Direct.opens_reply,
      ``Witness.Site.Example.accepts_reply,
      ``Witness.Site.SampleRun.branches,
      ``Witness.Site.Driver.Effect.bind,
      ``Witness.Site.Driver.Effect.get,
      ``Witness.Site.Driver.Effect.pure,
      ``Witness.Site.Driver.Effect.caught,
      ``Witness.Site.Driver.Segment.finish,
      ``Witness.Site.Driver.Segment.wait,
      ``Witness.Site.Driver.connect_result,
      ``Witness.Site.Handshake.check_of_accepted,
      ``Witness.Site.Driver.event_messages,
      ``Witness.Site.Driver.executes,
      ``Witness.Site.Driver.first_wait,
      ``Witness.Site.Driver.fits,
      ``Witness.Site.Driver.clear_step,
      ``Witness.Site.Driver.encrypted_step,
      ``Witness.Site.Driver.clock_segment,
      ``Witness.Site.Driver.read_clear,
      ``Witness.Site.Driver.read_cipher,
      ``Witness.Site.Driver.drain_one,
      ``Witness.Site.Driver.Records.run,
      ``Witness.Site.Driver.pump,
      ``Witness.Site.Example.offer_selected,
      ``Witness.Site.Example.offer_sent,
      ``Witness.Site.Driver.output_segment,
      ``Witness.Site.Driver.cv_length,
      ``Witness.Site.Driver.finish_length,
      ``Witness.Site.Driver.packets,
      ``Witness.Site.Driver.five_records,
      ``Witness.Site.Driver.second_connect,
      ``Witness.Site.Example.driver_trace,
      ``Conditional.origins,
      ``Conditional.Environment.model,
      ``Foundations.HonestServer.origins,
      ``Foundations.Origins.signed_origin,
      ``Foundations.Origins.prior_iff,
      ``Foundations.Origins.match_of_signed,
      ``Foundations.Origins.split_session,
      ``Foundations.Origins.session_bound,
      ``Foundations.Origins.unique_of_match,
      ``Foundations.Origins.repeated_random_bound,
      ``Targets.Game.unique_capture,
      ``Targets.Game.validation_time,
      ``Targets.Recorder.recording_of_induction,
      ``Targets.Recorder.handshake_extracted,
      ``Targets.Recorder.instrument_erases,
      ``Foundations.Authority.path_source,
      ``Foundations.Authority.certificate_source,
      ``Foundations.Authority.path_checks,
      ``Foundations.Authority.tbs_eq,
      ``Foundations.Authority.authorized_or_forgery,
      ``Witness.Site.Example.enrollment_canonical,
      ``Witness.Site.Exchange.nonzero,
      ``Witness.Site.UniformRng.draws,
      ``Witness.Site.Capacity.connect_calls,
      ``Witness.Site.Example.ordinary_acceptance,
      ``Witness.Site.Example.client_steps,
      ``Witness.Site.Example.ordinary_delivery,
      ``Witness.Site.Example.interoperation,
      ``Witness.Site.Example.delivery_iff,
      ``Witness.Site.Example.delivery_probability,
      ``Witness.Site.Example.relay_terminates,
      ``Witness.Site.Example.relay_covered,
      ``Witness.Site.Example.implementation_delivery,
      ``Composition.Law.union_bound,
      ``Targets.Game.reported_unique,
      ``Targets.Captured.binding_iff,
      ``Targets.Captured.exceptional_version,
      ``Targets.Captured.extraction,
      ``Targets.Game.transcript_event,
      ``Targets.Game.transcript_bound_iff,
      ``Foundations.Authority.certificate_index,
      ``Foundations.Authority.captured_forgery,
      ``Foundations.Authority.authorization_of_circuits,
      ``Foundations.Signatures.captured_tag,
      ``Foundations.Signatures.parsed_unique,
      ``Foundations.Signatures.win_of_capture,
      ``Foundations.Signatures.new_or_overrun,
      ``Foundations.Signatures.new_message_bound,
      ``Foundations.Signatures.signature_bound,
      ``Foundations.Origins.transcript_bound,
      ``Witness.Site.Capacity.host_use,
      ``Witness.Site.Capacity.checked_of_certificate,
      ``Witness.Site.Example.execution,
      ``Witness.Site.Example.fixed_instance,
      ``Witness.Site.Example.fixed_realizable,
      ``Witness.Site.Example.unauthorized_certificate,
      ``Witness.Site.Example.authorization,
      ``Witness.Site.Example.security_of_work,
      ``Witness.Site.Example.assurance_of_work,
      ``Witness.Site.Example.complete_of_work,
      ``Witness.necessary_price, ``Witness.hash_bytes_required, ``Witness.channel_required] do
    let axioms ← Lean.collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {name}"
