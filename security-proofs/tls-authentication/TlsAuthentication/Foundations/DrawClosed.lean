module

public import TlsAuthentication.Foundations.DrawStart
import all TlsAuthentication.Foundations.DrawStart
import all TlsAuthentication.Foundations.ReplayLog
import all TlsAuthentication.Foundations.CaptureRun
import all TlsAuthentication.Foundations.AnnotateConnect
import all TlsAuthentication.Foundations.CaptureFlight
import all TlsAuthentication.Targets.Client
import all Spec
import all tls.Connection
import all tls.Connection.State
import all tls.Connection.Driver
import all Partial
import all HostComp

/-! # An accepting suffix excludes closure at every earlier suspension -/

namespace TlsAuthentication.Targets.Recorder
open Spec.TlsConn Composition Experiment

variable {addr : Vector UInt8 4} {host : Spec.Host} {ans : Spec.Answers}
  {s t last : State} {i : Nat} {xs : List (Call × Result)} {tr : Trace}
  {reply : Result} {env : Env} {n m : Count}

private theorem stays_shut (shut : Shut s) (run : At ans n continueHandshake env s () t m) :
    Shut t := by
  obtain ⟨outside,closed,r,stage⟩ := shut
  unfold continueHandshake at run
  obtain ⟨_,_,_,read,h⟩ := at_bind run
  obtain ⟨rfl,rfl,rfl⟩ := at_get read
  simp only [State.inMessage,outside,Bool.false_eq_true,↓reduceIte] at h
  unfold receiveHandshake at h
  obtain ⟨_,_,_,read,h⟩ := at_bind h
  obtain ⟨rfl,rfl,rfl⟩ := at_get read
  simp only [stage,Bool.false_eq_true,↓reduceIte] at h
  obtain ⟨_,_,_,read,h⟩ := at_bind h
  obtain ⟨rfl,rfl,rfl⟩ := at_get read
  simp only [stage,↓reduceIte] at h
  obtain ⟨_,_,_,read,h⟩ := at_bind h
  obtain ⟨rfl,rfl,rfl⟩ := at_get read
  rw [ite_eq_left closed] at h
  obtain ⟨_,frame,still⟩ := drop_input (at_ok h) closed
  exact ⟨by rw [frame.received,outside],still,r,frame.stage.trans stage⟩

private theorem shut_after (c : Command) (shut : Shut (core s))
    (run : stepAt (spec addr) host i s c.call = .done (t,reply))
    (live : t.stage ≠ .failed) : Shut (core t) := by
  by_cases conn : c.call = .connect
  · have alive := previous_alive c run live
    rw [conn] at run
    rcases live_connect (addr := addr) (s := s) (ans := host (i+1)) run alive live with
      ⟨st,rfl⟩ | ⟨a,b,_,_,⟨st,rfl⟩,⟨st',rfl⟩,_,go⟩
    · exact shut
    · have after := stays_shut (by exact shut) go
      exact after
  rw [(passive c conn run).1]
  exact shut

public theorem open_before_accept
    (cmds : ∀ q ∈ xs.map Prod.fst, ∃ c : Command, q = c.call)
    (connected : last.stage = .connected)
    (logged : Logged (instrument actual) addr host i s xs last tr) : ¬ Shut (core s) := by
  induction logged with
  | nil =>
    rintro ⟨_,_,_,wait⟩
    change _ = Stage.handshake _ at wait
    have bad := connected.symm.trans wait
    cases bad
  | @cons _ _ q _ mid _ later last _ run _ _ _ _ _ more ih =>
    obtain ⟨c,rfl⟩ := cmds q List.mem_cons_self
    have cs := fun q (hq : q ∈ later.map Prod.fst) => cmds q (List.mem_cons_of_mem _ hq)
    have live : last.stage ≠ .failed := by rw [connected]; intro bad; cases bad
    have keep := plays_alive (logged_plays more) cs live
    intro shut
    exact ih cs connected (shut_after c shut run keep)

public theorem start_chunk {cfg : Config} {raw out : Bytes}
    (before : Tracked cfg (core s) [] raw out)
    (run : (Spec.TlsConn.step addr s .connect).run.run ans = .done (t,reply))
    (live : t.stage ≠ .failed) (openAfter : ¬ Shut (core t)) :
    actual addr s ans ≠ [] := by
  have start := at_start before
  have alive : s.stage ≠ .failed := by
    change (core s).stage ≠ .failed
    rw [start]
    intro bad; cases bad
  obtain ⟨_,_,_,_,_,_,_,post⟩ :=
    actual_advances addr cfg s t reply ans [] raw out alive (.inl before) run live
  intro empty
  rw [empty] at post
  exact connect_leaves_start before run live (at_start (s := core t) (post.resolve_right openAfter))

end TlsAuthentication.Targets.Recorder
