module

public import TlsAuthentication.Invariant
public import TlsAuthentication.Resume
import all tls.ClientComp

/-! # Recover the last message and the final action segment of a checked flight -/

namespace TlsAuthentication.Bridge
open Spec.TlsConn Experiment

variable {p q z : ClientComp Unit} {xs ys : Trace} {s t : State} {env : Env} {cfg : Config}

public theorem join_path (a : Follows p xs q) (b : Follows q ys z) :
    Follows p (xs ++ ys) z := by
  induction a with
  | stop => exact b
  | recv m ok _ ih => exact .recv m ok (ih b)
  | act r _ ih => exact .act r (ih b)

private theorem finish_path (a : Follows p xs q) (b : Runs q ys () []) :
    Runs p (xs ++ ys) () [] := by
  induction a with
  | stop => exact b
  | recv m ok _ ih => exact .recv m ok (ih b)
  | act r _ ih => exact .act r (ih b)

private theorem Segment.destination (seg : Segment env p s xs t) :
    (∃ r, t.stage = .handshake r ∧ Follows p xs (.awaitMessage r.types r.resume)) ∨
      (t.stage = .connected ∧ Runs p xs () []) := by
  induction seg with
  | done => exact .inr ⟨rfl, .done⟩
  | wait => exact .inl ⟨_, rfl, .stop⟩
  | act r _ _ ih =>
    rcases ih with ⟨v, e, path⟩ | ⟨e, run⟩
    · exact .inl ⟨v, e, .act r path⟩
    · exact .inr ⟨e, .act r run⟩

/-- Scan for the last received message and the exact actions since then. A receive
resets the accumulator, so no earlier installation can serve as the final one. -/
private def scanStep (acc : Option Incoming × Trace) : Step → Option Incoming × Trace
  | .incoming m => (some m, [])
  | .action op r => (acc.1, acc.2 ++ [.action op r])

private def scan (xs : Trace) := xs.foldl scanStep (none, [])

private theorem Segment.scan_tail (seg : Segment env p s xs t)
    (m : Option Incoming) (pre : Trace) :
    xs.foldl scanStep (m, pre) = (m, pre ++ xs) := by
  induction seg generalizing pre with
  | done | wait => simp
  | act r _ _ ih =>
    rw [List.foldl_cons, scanStep]
    exact (ih _).trans (by simp)

private theorem Segment.seen {es : List Event} (seg : Segment env p s xs t)
    (seen : Seen ys es) : Seen (ys ++ xs) es := by
  intro m mem
  rcases List.mem_append.mp mem with past | actOnly
  · exact seen m past
  · suffices ∀ {p s xs t}, Segment env p s xs t → Step.incoming m ∉ xs by
      exact (this seg actOnly).elim
    intro p s xs t h
    induction h with
    | done | wait => simp
    | act _ _ _ ih => simp [ih]

private theorem scan_checked {w : Flight} (checked : w.Checked cfg xs) :
    (scan xs).1 = some w.finished ∧ w.install <:+ (scan xs).2 := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, start, path, verify⟩ := checked
  obtain ⟨_, _, _, _, _, valid⟩ := path
  obtain ⟨pre, first⟩ := start
  obtain ⟨cert, second⟩ := valid.suffix
  obtain ⟨sig, third⟩ := verify.suffix
  unfold scan
  rw [← first, second, third]
  simp only [List.foldl_append, List.foldl_cons, scanStep, Flight.install, List.foldl_nil]
  exact ⟨trivial, ⟨[_, _, _], rfl⟩⟩

/-- Before the first resume the trace is empty. Later resumes occur immediately after
a receive, with an empty buffer whenever that message ended its record. -/
@[expose] public def Ready (cfg : Config) (s : State) (p : ClientComp Unit) : Prop :=
  ∃ xs, Follows (handshake cfg) xs p ∧ Seen xs s.events ∧
    (xs = [] ∨ ∃ pre m, xs = pre ++ [.incoming m] ∧
      (m.endsRecord = true → s.received.handshakeBytes = []))

private theorem final_actions {pre : Trace} {w : Flight}
    (seg : Segment env p s xs t)
    (cut : pre = [] ∨ ∃ prior m, pre = prior ++ [.incoming m] ∧
        (m.endsRecord = true → s.received.handshakeBytes = []))
    (checked : w.Checked cfg (pre ++ xs)) :
    s.received.handshakeBytes = [] ∧ w.install <:+ xs := by
  obtain ⟨last, keys⟩ := scan_checked checked
  have ends := checked.2.2.2.1
  unfold scan at last keys
  rcases cut with rfl | ⟨prior, m, rfl, bound⟩
  · rw [List.nil_append, seg.scan_tail] at last
    cases last
  · simp only [List.foldl_append, List.foldl_cons, List.foldl_nil, scanStep, seg.scan_tail,
      List.nil_append] at last keys
    cases last
    exact ⟨bound ends, keys⟩

public theorem segment_good (seg : Segment env p s xs t)
    (hc : s.cfg = cfg) (pos : s.received.messagePosition = .outside)
    (ready : Ready cfg s p) : Good cfg t := by
  obtain ⟨pre, path, seen, cut⟩ := ready
  obtain ⟨config, events, received⟩ := seg.frame
  have log : Seen (pre ++ xs) t.events := events.symm ▸ seg.seen seen
  refine ⟨config.trans hc, by rw [received, pos], ?_, ?_⟩
  · intro r stage
    rcases seg.destination with ⟨r', eq, tail⟩ | ⟨eq, _⟩
    · rw [stage] at eq
      cases eq
      exact ⟨_, join_path path tail, log⟩
    · rw [stage] at eq
      cases eq
  · intro done
    rcases seg.destination with ⟨_, eq, _⟩ | ⟨_, tail⟩
    · rw [done] at eq
      cases eq
    have run := finish_path path tail
    obtain ⟨w, flight⟩ := authentication_with_transcript run
    obtain ⟨empty, suffix⟩ := final_actions seg cut flight.checked
    obtain ⟨read, write⟩ := seg.installs suffix
    exact ⟨by rw [received, empty], w, ⟨_, run, flight⟩, flight.checked.reported log,
      read, write⟩

end TlsAuthentication.Bridge
