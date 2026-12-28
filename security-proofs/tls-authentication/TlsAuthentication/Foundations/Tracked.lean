module

public import TlsAuthentication.Foundations.Receipt
public import TlsAuthentication.Foundations.AnnotateActions
public import TlsAuthentication.Foundations.CaptureProof
public import TlsAuthentication.FlightPath
import all tls.Connection.State
import all tls.Connection.Driver
import all tls.ClientComp
import all tls.Client
import all HostComp
import all Partial

/-!
# A trace invariant local to the initial client

The trace and two byte totals are ghost parameters. Each transition
has a single annotation and a single input/output delta that work for
*all* prior ghost histories compatible with the current state.
-/

namespace TlsAuthentication.Targets.Recorder
open Spec.TlsConn Spec.Tlsext
open Spec (Answers)

public abbrev Assertion := Config → Invariant

/-- A call that has observed peer closure while still waiting cannot
reach a successful initial connection. The driver may drop more data. -/
@[expose] public def Shut (s : State) : Prop :=
  s.received.messagePosition = .outside ∧ s.receivedClose = true ∧
    ∃ r, s.stage = .handshake r

@[expose] public def Phase (cfg : Config) (s : State) (xs : Trace) (raw : Bytes) : Prop :=
  match s.stage with
  | .failed => False
  | .start => xs = [] ∧ Receipt (rx xs) s.records.readKeys s.received.handshakeBytes raw
  | .handshake r =>
    Follows (handshake cfg) xs (.awaitMessage r.types r.resume) ∧
      WaitingRead (rx xs) s.records.readKeys s.received.handshakeBytes raw
  | .connected =>
    Runs (handshake cfg) xs () [] ∧ s.received.handshakeBytes = [] ∧
      Receipt (rx xs) s.records.readKeys s.received.handshakeBytes raw ∧
      ∀ b w, extractFlight xs = some (b,w) →
        s.records.readKeys.map TrafficKeys.secret = some w.completed.serverApplicationSecret ∧
        s.records.writeKeys.map TrafficKeys.secret = some w.completed.clientApplicationSecret

public structure Tracked (cfg : Config) (s : State) (xs : Trace) (raw out : Bytes) : Prop where
  config : s.cfg = cfg
  outside : s.received.messagePosition = .outside
  written : Written xs out s.records.writeKeys s.records.sentChangeCipherSpec
  phase : Phase cfg s xs raw

@[expose] public def Total : Assertion :=
  fun cfg s xs raw out => Tracked cfg s xs raw out ∨ Shut s

@[expose] public def Possible (I : Assertion) (s : State) : Prop :=
  ∃ cfg xs raw out, I cfg s xs raw out

/-- The counters are those of the actual host part. The suffix of the
next call is handled separately by the outer API induction. -/
@[expose] public def Effect (I J : Assertion) (env : Env) (ans : Answers)
    (n : Count) (s : State) (m : Count) (t : State) : Prop :=
  ∃ (chunk : Trace) (taken added : Bytes),
    t.events = s.events ++ incomingEvents chunk ∧
    (∀ k, Step.action .now k ∈ chunk → k = env.now) ∧
    (replayDraws env s.rng chunk).runFrom ans n = (some t.rng,m) ∧
    s.transport.input = taken ++ t.transport.input ∧
    t.transport.output = s.transport.output ++ added ∧
    ∀ cfg past raw out, I cfg s past raw out →
      J cfg t (past ++ chunk) (raw ++ taken) (out ++ added)

variable {I J K : Assertion} {env : Env} {ans : Answers} {n m l : Count}
  {s t u : State} {cfg : Config} {xs : Trace} {raw out : Bytes}

public theorem Effect.next (e : Effect I J env ans n s m t) (pre : Possible I s) :
    Possible J t := by
  obtain ⟨_, _, _, _, _, _, _, _, update⟩ := e
  obtain ⟨_, _, _, _, ok⟩ := pre
  exact ⟨_, _, _, _, update _ _ _ _ ok⟩

public theorem Effect.trans (e : Effect I J env ans n s m t)
    (f : Effect J K env ans m t l u) : Effect I K env ans n s l u := by
  obtain ⟨xs, a, b, events, times, rng, input, output, update⟩ := e
  obtain ⟨ys, c, d, events', times', rng', input', output', update'⟩ := f
  refine ⟨xs ++ ys, a ++ c, b ++ d, ?_, ?_, replay_append_at rng rng', ?_, ?_, ?_⟩
  · simp only [events', events, incomingEvents, List.filterMap_append, List.append_assoc]
  · intro k mem
    exact (List.mem_append.mp mem).elim (times k) (times' k)
  · rw [input, input', List.append_assoc]
  · rw [output', output, List.append_assoc]
  · intro cfg past raw out h
    simp only [← List.append_assoc]
    exact update' _ _ _ _ (update _ _ _ _ h)

public theorem Effect.quiet (events : t.events = s.events) (rng : t.rng = s.rng)
    (input : s.transport.input = t.transport.input)
    (output : t.transport.output = s.transport.output)
    (preserve : ∀ c p a b, I c s p a b → J c t p a b) : Effect I J env ans n s n t := by
  refine ⟨[], [], [], events.trans (List.append_nil _).symm, by simp, ?_, input,
    output.trans (List.append_nil _).symm, ?_⟩
  · rw [rng]; rfl
  · simpa only [List.append_nil] using preserve

public theorem Effect.refl : Effect I I env ans n s n s :=
  .quiet rfl rfl rfl rfl (fun _ _ _ _ => id)

public theorem Effect.weaken (e : Effect I J env ans n s m t)
    (imp : ∀ c p a b, J c t p a b → K c t p a b) : Effect I K env ans n s m t := by
  obtain ⟨xs, a, b, h, i, j, k, l, f⟩ := e
  exact ⟨xs,a,b,h,i,j,k,l,fun c p u v e => imp _ _ _ _ (f c p u v e)⟩

public theorem at_pure {α} {x y : α} (h : At ans n (pure x) env s y t m) :
    x = y ∧ s = t ∧ n = m := by
  cases h
  exact ⟨rfl,rfl,rfl⟩

public theorem at_get {x : State} (h : At ans n get env s x t m) :
    s = x ∧ s = t ∧ n = m := by
  cases h
  exact ⟨rfl,rfl,rfl⟩

public theorem at_modify {f : State → State} {x : Unit} (h : At ans n (modify f) env s x t m) :
    f s = t ∧ n = m := by
  cases h
  exact ⟨rfl,rfl⟩

/-- Accumulate the same annotated transitions for a full loop or an early break. -/
public theorem loop_effect {β : Type} {range : Std.Legacy.Range} {init y : β}
    {f : Nat → β → AlertOp (ForInStep β)}
    (body : ∀ i acc s x t n m, Possible I s → At ans n (f i acc) env s x t m →
      Effect I I env ans n s m t)
    (pre : Possible I s) (h : At ans n (forIn range init f) env s y t m) :
    Effect I I env ans n s m t := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range'] at h
  generalize List.range' _ _ _ = is at h
  induction is generalizing init s n with
  | nil =>
    rw [List.forIn_nil] at h
    obtain ⟨_,rfl,rfl⟩ := at_pure h
    exact .refl
  | cons i is ih =>
    rw [List.forIn_cons] at h
    obtain ⟨x,mid,j,first,rest⟩ := at_bind h
    have step := body i init s x mid n j pre first
    cases x with
    | done b =>
      obtain ⟨_,rfl,rfl⟩ := at_pure (x := b) rest
      exact step
    | yield b => exact step.trans (ih (step.next pre) rest)

end TlsAuthentication.Targets.Recorder
