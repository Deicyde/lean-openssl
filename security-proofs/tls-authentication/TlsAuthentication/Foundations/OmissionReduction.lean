module

public import TlsAuthentication.Foundations.AlignRandom
public import TlsAuthentication.Foundations.NonceTape
public import TlsAuthentication.Foundations.SampledSignature
public import TlsAuthentication.Foundations.TranscriptBound

/-!
# From a replay of the generator experiment to the original transcript bound

Only the first 32 bytes of the ideal generator tape must remain unknown
when choosing the hash player. The actual seed, entire original experiment,
and remaining ideal randomness may be fixed in its charged description.
There is no distributional assumption about ServerHello or network input.
-/

namespace TlsAuthentication.Foundations.Origins
open Targets Composition Experiment Spec.TlsConn

variable {Ω S : Type} {d : Deployment Ω S} {plan : ServicePlan S}
  {en : Enrollment Ω} {r : Recorder} {q : Resources} {e : Advantages}

/-- Pointwise correspondence on the ideal experiment. Record the first draw,
both sides of the signing operation, and the three wire outputs. No claim
about different messages or equality of hash values is needed. -/
@[expose] public def IdealReplay (cfg : Config) (nonce : Bytes) (p : Oracle.Player) : Prop :=
  ∃ (t rest : Trace) (b c : Wire) (w : Flight) (h : History) (id : Nat) (peer : ServerSend),
    t = .action (.draw .publicDrbg 32) nonce :: rest ∧
    Runs (handshake cfg) t () [] ∧ b.Records t ∧
    w.CheckedAt cfg (fun xs => PostHello w.before t xs ∧ b.Negotiated cfg t w.before xs) ∧
    b.sentinel = true ∧ Issued h id peer c ∧ Channel.Offered peer.beforeFinished.suite ∧
    c.signedBytes peer.beforeFinished.suite = signedBytes w ∧
    let result := Oracle.run p (Circuit.octets nonce) (fun _ q => (q.left, [])) []
    result.1 = Wire.bytes b.clientHello ∧ result.2.left = w.certified.transcript ∧
      result.2.right = c.throughCertificate peer.beforeFinished.suite

public theorem ideal_replay_win {cfg : Config} {nonce : Bytes} {p : Oracle.Player}
    (replayed : IdealReplay cfg nonce p) : TranscriptHash.Win nonce p := by
  obtain ⟨t, rest, b, c, w, _, _, peer, first, run, wire, body, omitted, issued,
    offered, same, hello, left, right⟩ := replayed
  obtain ⟨tail, actual⟩ := ideal_first_draw body
  have draw := (List.cons.inj (first.symm.trans actual)).1
  have eq : nonce = firstRandom b := by cases draw; rfl
  subst nonce
  unfold TranscriptHash.Win
  dsimp only
  rw [hello, left, right]
  exact ideal_digest_inputs run wire body omitted issued offered same

/-- Two circuit constructions. The first charged circuit runs once against
either generator. In the ideal case the original sample and suffix can
be fixed before compiling the one-query transcript player. -/
@[expose] public def OmissionCircuits (d : Deployment Ω S) (plan : ServicePlan S)
    (en : Enrollment Ω) (q : Resources) (r : Recorder) : Prop :=
  ∀ a : d.Attacker, ∃ tester, Oracle.Eligible q.generator tester ∧
    (∀ ω, d.law.support ω → ¬ Meter.Overrun d q.draws a ω →
      d.game.AtFlight r a SignedOmission ω →
      ∀ tape : Bytes, tape.length = q.draws → Generator.Test d plan en ω tester false tape) ∧
    ∀ (ω : Ω) (suffix : Bytes), ∃ player, Oracle.Eligible (q.limits 1) player ∧
      (d.law.support ω → suffix.length = q.draws - 32 →
        ∀ nonce : Bytes, nonce.length = 32 →
          Generator.Test d plan en ω tester true (nonce ++ suffix) →
          IdealReplay (d.publicInput ω).cfg nonce player)

/-- A single hash challenge suffices, including for retry. -/
public theorem omission_one_hash (width : 32 ≤ q.draws)
    (circuits : OmissionCircuits d plan en q r)
    (gen : GeneratorSecurity d plan en q.generator e.generator)
    (hash : TranscriptHashSecurity (q.limits 1) e.hash) (a : d.Attacker) :
    d.law.probability (fun ω => ¬ Meter.Overrun d q.draws a ω ∧
      d.game.AtFlight r a SignedOmission ω) ≤ e.generator + e.hash := by
  let n := q.draws - 32
  let law := Generator.trialLaw d.law n
  have split : 32 + n = q.draws := Nat.add_sub_of_le width
  have joint : Generator.Product d.law law Prod.fst Generator.tape q.generator.bytesPerPart := by
    change Generator.Product _ _ _ _ q.draws
    exact split ▸ Generator.trial_product d.law n
  obtain ⟨tester, fits, real, ideal⟩ := circuits a
  have hybrid := (gen law Prod.fst _ joint tester fits).1
  have second : law.probability (fun x =>
      Generator.Test d plan en x.1 tester true (Generator.tape x)) ≤ e.hash := by
    apply Generator.nonce_bound d.law n hash
    rintro ⟨ω, suffix⟩
    obtain ⟨player, size, replay⟩ := ideal ω suffix
    refine ⟨player, size, ?_⟩
    rintro ⟨u, nonce, rest⟩ hw pair hit
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj pair
    obtain ⟨hu, hn, hr⟩ := (Generator.trial_support _ _ _).mp hw
    exact ideal_replay_win (replay hu hr nonce hn hit)
  rw [Rat.add_comm] at hybrid
  rw [← joint.2.1]
  have first := law.probability_le_add
    (P := fun x => ¬ Meter.Overrun d q.draws a x.1 ∧ d.game.AtFlight r a SignedOmission x.1)
    (Q := fun x => Generator.Test d plan en x.1 tester false (Generator.tape x))
    (Bad := fun _ => False) (fun x hx _ h =>
      real _ ((Generator.trial_support _ _ _).mp hx).1 h.1 h.2 _ (joint.1.1 x hx))
  rw [law.probability_false, Rat.add_zero] at first
  exact Rat.le_trans first (Rat.le_trans hybrid (Rat.add_le_add_left.mpr second))

public theorem omission_of_circuits (width : 32 ≤ q.draws) (errors : e.Nonnegative)
    (circuits : OmissionCircuits d plan en q r)
    (gen : GeneratorSecurity d plan en q.generator e.generator)
    (hash : TranscriptHashSecurity (q.limits 1) e.hash) : OmissionEstimate d r q e := by
  intro a
  refine Rat.le_trans (omission_one_hash (e := e) width circuits gen hash a)
    (Rat.add_le_add_left.mpr ?_)
  rw [show (2 : Rat) = 1 + 1 by decide +kernel, Rat.add_mul, Rat.one_mul]
  simpa only [Rat.add_zero] using (Rat.add_le_add_left (c := e.hash)).mpr errors.2.2.2.1

public theorem transcript_of_circuits (env : Conditional.Environment d plan en q)
    (errors : e.Nonnegative)
    (gen : GeneratorSecurity d plan en q.generator e.generator)
    (sig : SignatureSecurity d.game plan.signCoins plan.slots
      (q.limits d.limits.rounds) e.signature)
    (hash : TranscriptHashSecurity (q.limits 1) e.hash)
    (sim : Signatures.SampledSimulation d plan q r)
    (replay : OmissionCircuits d plan en q r)
    (v : VerifiedImplementation d.address)
    (pki : d.game.AuthorizationBound r (budget d v plan q e)) :
    d.game.TranscriptBound r (budget d v plan q e) :=
  transcript_of_new env.server pki
    (Signatures.sampled_new_or_overrun (e := e) env.registry env.coins sim sig)
    (omission_of_circuits (Nat.le_trans (by decide) env.cost.draws) errors replay gen hash)

end TlsAuthentication.Foundations.Origins
