module

public import TlsAuthentication.Assembly
public import TlsAuthentication.Foundations.SignatureTag
import all TlsAuthentication.Signature

/-!
# From the original signature checker and a simulated log to the signature game

This reduction uses the actual client signing input even if the client's
transcript differs from the network transcript. No signing-oracle query
may introduce a disclosure or a signed message absent from the real log.
-/

namespace TlsAuthentication.Foundations.Signatures
open Targets Composition Experiment Spec.Tlsext
open Spec.TlsConn (spec VerifiedImplementation)

variable {Ω S : Type} {d : Deployment Ω S} {plan : ServicePlan S}
  {r : Recorder} {q : Resources} {e : Advantages}

/-- Only the two projections consulted by the primitive game need to
correspond. Multiple directory entries may contain the same key. -/
@[expose] public def Mirrors (h : History) (st : State) : Prop :=
  (∀ k ∈ st.revealed, Entry.corrupt k ∈ h) ∧
    ∀ pair ∈ st.signed, ∃ op, Entry.sign op ∈ h ∧ op.key = pair.1 ∧ op.input = pair.2

/-- Project the parsed bytes and the client's actual context. This is
independent of success of the primitive verifier and of previous queries. -/
@[expose] public def Copies (p : PublicInput) (w : Flight) (m : Oracle.Move) : Prop :=
  (∃ entry, p.directory[m.index]? = some entry ∧ entry.key = w.key) ∧
  m.left = signedBytes w ∧
  ∀ cv, ParsedSignature w.signature.toHandshake cv →
    m.tag = tag cv.algorithm ∧ m.right = cv.signature.items

/-- A resource-limited player fixed before sampling, with an output and
log correspondence on every supported, metered, authorized capture.
No freshness, wire binding, or hypothesis about previous signatures. -/
@[expose] public def Simulation (d : Deployment Ω S) (plan : ServicePlan S)
    (q : Resources) (r : Recorder) : Prop :=
  ∀ a : d.Attacker, ∃ player, Oracle.Eligible (q.limits d.limits.rounds) player ∧
    ∀ ω, d.law.support ω → ¬ Meter.Overrun d q.draws a ω →
    ∀ v, execute (spec d.address) (d.game.sample a ω).input = .done v →
      (Spec.TlsConn.Call.connect, Spec.TlsConn.Result.ret 1) ∈ v.log →
    ∀ last t b w, Captured r d.address (d.game.sample a ω) v last t b w →
    (d.publicInput ω).Allows (d.publicInput ω).cfg.host w.key →
    let s := d.initial ω
    let p := d.publicInput ω
    let result := Oracle.run player (Circuit.initialBits p)
      (query d.server s p (plan.signCoins s) plan.slots) {}
    Mirrors (d.game.log a ω v) result.1 ∧ Copies p w result.2

public theorem win_of_capture {a : d.Attacker} {ω : Ω} {view : Observation}
    {last : Spec.TlsConn.State} {t : Trace} {b : Wire} {w : Flight} {player : Oracle.Player}
    (cap : Captured r d.address (d.game.sample a ω) view last t b w)
    (fresh : Fresh (d.publicInput ω) (d.game.log a ω view))
    (allowed : (d.publicInput ω).Allows (d.publicInput ω).cfg.host w.key)
    (new : ¬ Prior (d.game.log a ω view) w)
    (sim : let s := d.initial ω
           let p := d.publicInput ω
           let result := Oracle.run player (Circuit.initialBits p)
             (query d.server s p (plan.signCoins s) plan.slots) {}
           Mirrors (d.game.log a ω view) result.1 ∧ Copies p w result.2) :
    Win d.server (d.initial ω) (d.publicInput ω) (plan.signCoins (d.initial ω)) plan.slots player := by
  unfold Win
  dsimp only at sim ⊢
  generalize Oracle.run player _ _ _ = result at sim ⊢
  obtain ⟨⟨disclosed, signed⟩, ⟨entry, found, key⟩, msg, payload⟩ := sim
  obtain ⟨cv, parsed, _, _, valid⟩ := accepts_of_evidence cap.2.2.2.2.2.2.2
  obtain ⟨alg, sig⟩ := payload cv parsed
  refine ⟨entry, cv.algorithm, found, ?_, ?_, ?_, ?_⟩
  · rw [alg]
    exact captured_tag cap parsed
  · rw [key]
    exact fun hk => fresh _ allowed (disclosed _ hk)
  · rw [key, msg]
    intro old
    obtain ⟨op, mem, k, m⟩ := signed _ old
    exact new ⟨op, mem, k, m⟩
  · rw [key, msg, sig]
    exact valid

/-- Paying for the overrun also covers all unmetered executions. -/
public theorem new_or_overrun (sim : Simulation d plan q r)
    (game : SignatureSecurity d.game plan.signCoins plan.slots
      (q.limits d.limits.rounds) e.signature) (a : d.Attacker) :
    d.law.probability (fun ω => Meter.Overrun d q.draws a ω ∨
      d.game.AtFlight r a (fun p h _ _ w => p.Allows p.cfg.host w.key ∧ ¬ Prior h w) ω) ≤
      e.signature + worst d (Meter.Overrun d q.draws) := by
  obtain ⟨player, eligible, mirror⟩ := sim a
  refine Rat.le_trans (d.law.probability_le_add ?_)
    (Rat.le_trans (Rat.add_le_add_right.mpr (game player eligible))
      (Rat.add_le_add_left.mpr (Conditional.le_worst d (Meter.Overrun d q.draws) a)))
  intro ω hw within event
  obtain ⟨view, done, yes, fresh, last, t, b, w, cap, allowed, new⟩ := event.resolve_left within
  exact win_of_capture (d := d) (plan := plan) (a := a) (ω := ω) cap fresh allowed new
    (mirror ω hw within view done yes last t b w cap allowed)

/-- Stronger than SignatureBound, as the signed message is extracted even
when the wire and internal transcripts differ. -/
public theorem new_message_bound (sim : Simulation d plan q r)
    (game : SignatureSecurity d.game plan.signCoins plan.slots
      (q.limits d.limits.rounds) e.signature) (a : d.Attacker) :
    d.law.probability (d.game.AtFlight r a fun p h _ _ w =>
      p.Allows p.cfg.host w.key ∧ ¬ Prior h w) ≤
      e.signature + worst d (Meter.Overrun d q.draws) := by
  obtain ⟨player, eligible, mirror⟩ := sim a
  refine Rat.le_trans (d.law.probability_le_add ?_)
    (Rat.le_trans (Rat.add_le_add_right.mpr (game player eligible))
      (Rat.add_le_add_left.mpr (Conditional.le_worst d (Meter.Overrun d q.draws) a)))
  rintro ω hw within ⟨view, done, yes, fresh, last, t, b, w, cap, allowed, new⟩
  exact win_of_capture (d := d) (plan := plan) (a := a) (ω := ω) cap fresh allowed new
    (mirror ω hw within view done yes last t b w cap allowed)

public theorem signature_bound (sim : Simulation d plan q r)
    (game : SignatureSecurity d.game plan.signCoins plan.slots
      (q.limits d.limits.rounds) e.signature) (verified : VerifiedImplementation d.address) :
    d.game.SignatureBound r (budget d verified plan q e) := by
  intro a
  refine Rat.le_trans ?_ (new_message_bound (e := e) sim game a)
  have h := d.law.probability_le_add
    (P := d.game.AtFlight r a fun p h _ b w =>
      b.Binds w ∧ p.Allows p.cfg.host w.key ∧ ¬ Prior h w)
    (Q := d.game.AtFlight r a fun p h _ _ w => p.Allows p.cfg.host w.key ∧ ¬ Prior h w)
    (Bad := fun _ => False) (fun ω _ _ ⟨view, done, yes, fresh, last, t, b, w, cap, _, allowed, new⟩ =>
      ⟨view, done, yes, fresh, last, t, b, w, cap, allowed, new⟩)
  rw [d.law.probability_false, Rat.add_zero] at h
  exact h

end TlsAuthentication.Foundations.Signatures
