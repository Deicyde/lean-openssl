module

public import TlsAuthentication.Foundations.CaptureFlight
import all TlsAuthentication.Foundations.CaptureFlight
public import TlsAuthentication.Witness.Bio
import all Spec
import all tls.Connection
import all tls.Connection.Driver
import all tls.Connection.State
import all HostComp
import all Partial

/-!
# Reassembling recorded connects across arbitrary API calls

A connect can read only a prefix of available input and append some output.
The input it consumed and the bytes it generated remain cumulative under BIO
writes, partial drains, empty reads and error inspection. The induction uses
the actual schedule, including arbitrary unsuccessful intermediate calls.
-/

namespace TlsAuthentication.Targets.Recorder
open Spec.TlsConn Spec.Tlsext Composition Experiment
open Witness

public abbrev Invariant := State → Trace → Bytes → Bytes → Prop

/-- Remove both queues and the exhaustion bit. None of these fields needs
to be preserved by a passive API call. -/
@[expose] public def core (s : State) : State := {s with transport := {}}

@[expose] public def fed (qr : Call × Result) : Bytes :=
  match qr.1 with
  | .bioWrite bs => bs
  | _ => []

@[expose] public def drained (qr : Call × Result) : Bytes :=
  match qr with
  | (.bioRead _, .retBytes _ bs) => bs
  | _ => []

/-- Local obligation for a single live connect returning to the caller.
Both byte deltas are measured before any subsequent BIO call. -/
@[expose] public def Advances (addr : Vector UInt8 4) (log : Annotation) (P : Invariant) : Prop :=
  ∀ s t reply (ans : Spec.Answers) past consumed produced,
    s.stage ≠ .failed → P (core s) past consumed produced →
    (Spec.TlsConn.step addr s .connect).run.run ans = .done (t,reply) → t.stage ≠ .failed →
    let chunk := log addr s ans
    t.events = s.events ++ incomingEvents chunk ∧
    (∀ n, Step.action .now n ∈ chunk → n = ans .clock 0 / 10^9) ∧
    (replayDraws ⟨addr, ans .clock 0 / 10^9⟩ s.rng chunk).run ans = some t.rng ∧
    ∃ taken added, s.transport.input = taken ++ t.transport.input ∧
      t.transport.output = s.transport.output ++ added ∧
      P (core t) (past ++ chunk) (consumed ++ taken) (produced ++ added)

variable {addr : Vector UInt8 4} {host : Spec.Host} {i : Nat} {s t last : State}
  {cmd : Command} {reply : Result} {past consumed produced : Bytes}
  {log : Annotation} {P : Invariant}

private theorem passive (q : Command) (h : q.call ≠ .connect)
    (original : stepAt (spec addr) host i s q.call = .done (t,reply)) :
    core t = core s ∧
    t.transport.input = s.transport.input ++ fed (q.call,reply) ∧
    drained (q.call,reply) ++ t.transport.output = s.transport.output := by
  cases q with
  | connect => exact (h rfl).elim
  | getError ret =>
    have eq : stepAt (spec addr) host i s (.getError ret) =
        .done (s, .ret (errorCode s ret)) := rfl
    rw [Command.call, eq] at original
    cases original
    exact ⟨rfl, (List.append_nil _).symm, rfl⟩
  | feed bs =>
    rw [Command.call, Bio.feed] at original
    cases original
    exact ⟨rfl,rfl,rfl⟩
  | drain n =>
    rw [Command.call] at original
    cases n with
    | zero =>
      rw [Bio.drain_zero] at original
      cases original
      exact ⟨rfl,(List.append_nil _).symm,rfl⟩
    | succ n =>
      by_cases empty : s.transport.output = []
      · rw [Bio.read_empty _ _ _ _ _ empty] at original
        cases original
        exact ⟨rfl,(List.append_nil _).symm,rfl⟩
      rw [Bio.read_nonempty _ _ _ _ _ empty] at original
      cases original
      exact ⟨rfl,(List.append_nil _).symm,List.take_append_drop _ _⟩

private theorem previous_alive (q : Command)
    (original : stepAt (spec addr) host i s q.call = .done (t,reply))
    (live : t.stage ≠ .failed) : s.stage ≠ .failed := by
  intro failed
  by_cases active : q.call = .connect
  · rw [active] at original
    have stuck : stepAt (spec addr) host i s .connect =
        .done ({s with status.error := true}, .ret (-1)) := by
      cases s
      cases failed
      rfl
    rw [stuck] at original
    cases original
    exact live failed
  have same := (passive q active original).1
  exact live ((congrArg State.stage same).trans failed)

private theorem plays_nil {a b : (spec addr).State}
    (h : Plays (spec addr) host i a [] [] b) : a = b := by
  cases h
  rfl

private theorem plays_cons {a b : (spec addr).State} {q : Call}
    {qs : List Call} {rs : List Result}
    (h : Plays (spec addr) host i a (q::qs) (reply::rs) b) :
    ∃ mid, stepAt (spec addr) host i a q = .done (mid,reply) ∧
      Plays (spec addr) host (i+1) mid qs rs b := by
  cases h with | cons step tail => exact ⟨_,step,tail⟩

private theorem plays_alive {pairs : List (Call × Result)}
    (steps : Plays (spec addr) host i s (pairs.map Prod.fst) (pairs.map Prod.snd) last)
    (commands : ∀ q ∈ pairs.map Prod.fst, ∃ c : Command, q = c.call)
    (live : last.stage ≠ .failed) : s.stage ≠ .failed := by
  induction pairs generalizing i s with
  | nil =>
    have eq : s = last := plays_nil steps
    exact eq.symm ▸ live
  | cons qr pairs ih =>
    obtain ⟨q,r⟩ := qr
    obtain ⟨c,rfl⟩ := commands q List.mem_cons_self
    obtain ⟨_,hop,tail⟩ := plays_cons steps
    exact previous_alive c hop (ih tail (fun q h => commands q (List.mem_cons_of_mem _ h)))

private theorem stamped {ans : Spec.Answers} {q : Call}
    (ok : (Spec.TlsConn.step addr s q).run.run ans = .done (t,reply)) :
    (instrument log).step addr s q ans = .done ((t,reply),
      if q = .connect then log addr s ans else []) := by
  unfold instrument
  dsimp only
  rw [ok]
  cases q <;> rfl

private theorem advance (h : Advances addr log P) (q : Command)
    {seen : Trace} (prev : P (core s) seen consumed produced)
    (original : stepAt (spec addr) host i s q.call = .done (t,reply))
    (live : t.stage ≠ .failed) :
    ∃ chunk taken added,
      (instrument log).step addr s q.call (host (i + 1)) = .done ((t,reply),chunk) ∧
      t.events = s.events ++ incomingEvents chunk ∧
      (∀ n, Step.action .now n ∈ chunk → n = host (i+1) .clock 0 / 10^9) ∧
      (replayDraws ⟨addr, host (i+1) .clock 0 / 10^9⟩ s.rng chunk).run (host (i+1)) =
        some t.rng ∧ (q.call ≠ .connect → chunk = []) ∧
      s.transport.input ++ fed (q.call,reply) = taken ++ t.transport.input ∧
      drained (q.call,reply) ++ t.transport.output = s.transport.output ++ added ∧
      P (core t) (seen ++ chunk) (consumed ++ taken) (produced ++ added) := by
  have marked := stamped (log := log) (addr := addr) (ans := host (i+1))
    (s := s) (q := q.call) original
  by_cases active : q.call = .connect
  · have prior := previous_alive q original live
    rw [active] at original
    obtain ⟨events, clock, rng, read, wrote, input, output, next⟩ :=
      h _ _ _ (host (i+1)) _ _ _ prior prev original live
    rw [ite_eq_left active] at marked
    refine ⟨_,read,wrote,marked,events,clock,rng,fun bad => (bad active).elim,?_,?_,next⟩
    · rw [active, show fed (.connect,reply) = [] by rfl, List.append_nil, input]
    · rw [active]; exact output
  obtain ⟨same,input,output⟩ := passive q active original
  rw [ite_eq_right active] at marked
  refine ⟨[],[],[],marked,?_,(fun _ mem => by cases mem),?_,fun _ => rfl,input.symm,?_,?_⟩
  · exact (congrArg State.events same).trans (List.append_nil _).symm
  · exact congrArg some (show s.rng = t.rng from (congrArg State.rng same).symm)
  · exact output.trans (List.append_nil _).symm
  · rw [same,List.append_nil,List.append_nil,List.append_nil]
    exact prev

/-- Lift a one-connect transition argument to the actual host-indexed
interaction. Only the end state must be live. The consumed prefix plus
unread input and the drained output plus residual agree exactly. -/
public theorem Advances.plays (h : Advances addr log P) {seen : Trace}
    {pairs : List (Call × Result)} (prev : P (core s) seen consumed produced)
    (steps : Plays (spec addr) host i s (pairs.map Prod.fst) (pairs.map Prod.snd) last)
    (commands : ∀ q ∈ pairs.map Prod.fst, ∃ c : Command, q = c.call)
    (live : last.stage ≠ .failed) :
    ∃ trace taken added, Logged (instrument log) addr host i s pairs last trace ∧
      s.transport.input ++ pairs.flatMap fed = taken ++ last.transport.input ∧
      pairs.flatMap drained ++ last.transport.output = s.transport.output ++ added ∧
      P (core last) (seen ++ trace) (consumed ++ taken) (produced ++ added) := by
  induction pairs generalizing i s seen consumed produced with
  | nil =>
    have eq : s = last := plays_nil steps
    subst s
    refine ⟨[],[],[],.nil,List.append_nil _,(List.append_nil _).symm,?_⟩
    simpa only [List.append_nil] using prev
  | cons qr pairs ih =>
    obtain ⟨q,r⟩ := qr
    obtain ⟨c,rfl⟩ := commands q List.mem_cons_self
    obtain ⟨mid,original,tail⟩ := plays_cons steps
    have cmds := fun q (m : q ∈ pairs.map Prod.fst) => commands q (List.mem_cons_of_mem _ m)
    have notFailed := plays_alive tail cmds live
    obtain ⟨chunk,read,wrote,marked,events,clock,rng,active,input,output,next⟩ :=
      advance h c prev original notFailed
    obtain ⟨trace,taken,added,logged,ins,outs,done⟩ := ih next tail cmds
    refine ⟨chunk ++ trace,read ++ taken,wrote ++ added,
      .cons original marked events clock rng active logged,?_,?_,?_⟩
    · rw [List.flatMap_cons, ← List.append_assoc,input,List.append_assoc,ins,
        List.append_assoc]
    · rw [List.flatMap_cons,List.append_assoc,outs,← List.append_assoc,output,
        List.append_assoc]
    · simpa only [List.append_assoc] using done

end TlsAuthentication.Targets.Recorder
