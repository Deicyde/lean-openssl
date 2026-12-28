module

public import TlsAuthentication.Foundations.TrackRead
public import TlsAuthentication.Foundations.TrackResume
public import TlsAuthentication.Foundations.AnnotateAdvance
import all tls.Connection.Driver
import all tls.Connection.State
import all tls.Client
import all tls.ClientComp
import all HostComp
import all Partial

/-!
# Following the initial handshake through the live connect loop

Calls made after a peer close while the handshake is suspended can
discard a record, but cannot resume the protocol. Completed connections
use the ordinary invariant with the verified application's keys.
-/
namespace TlsAuthentication.Targets.Recorder
open Spec.TlsConn

variable {env : Env} {ans : Spec.Answers} {n m : Count} {s t : State} {u : Unit}

private theorem discard {I : Assertion} (shut : Shut s)
    (h : At ans n dropRecord env s u t m) : Effect I Total env ans n s m t := by
  obtain rfl := drop_counts h
  obtain ⟨pos, close, wait⟩ := shut
  obtain ⟨raw, frame, still⟩ := drop_input (at_ok h) close
  refine ⟨[], raw, [], frame.events.trans (List.append_nil _).symm, by simp,
    by rw [frame.rng]; rfl, frame.input, frame.output.trans (List.append_nil _).symm, ?_⟩
  intro _ _ _ _ _
  exact .inr ⟨by rw [frame.received, pos], still, by rw [frame.stage]; exact wait⟩

private theorem initial (start : s.stage = .start)
    (h : At ans n (resume (handshake s.cfg)) env s u t m) :
    Effect Tracked Tracked env ans n s m t := by
  have init : Effect Tracked (ReadyFor (handshake s.cfg)) env ans n s n s := by
    refine .quiet rfl rfl rfl rfl ?_
    intro cfg past raw out st
    have ph := st.phase
    simp only [Phase, start] at ph
    exact ⟨st.config, st.outside, st.written, ph.2, by rw [ph.1,st.config]; exact .stop, .inl ph.1⟩
  exact init.trans (resumed h)

private theorem regular (h : Effect Tracked Tracked env ans n s m t) :
    Effect Tracked Total env ans n s m t :=
  h.weaken (fun _ _ _ _ ht => .inl ht)

variable (drain : ∀ {s t : State} {n m : Count} {u : Unit},
    Possible Tracked s → At ans n drainMessages env s u t m → Effect Tracked Tracked env ans n s m t)

include drain in
private theorem receive_tracked (pre : Possible Tracked s)
    (h : At ans n receiveHandshake env s u t m) : Effect Tracked Total env ans n s m t := by
  unfold receiveHandshake at h
  obtain ⟨_, _, _, read, h⟩ := at_bind h
  obtain ⟨rfl, rfl, rfl⟩ := at_get read
  dsimp only at h
  split at h
  case' h_1 =>
    rename_i start
    simp only [↓reduceIte] at h
    obtain ⟨_, _, _, read, h⟩ := at_bind h
    obtain ⟨rfl, rfl, rfl⟩ := at_get read
    obtain ⟨_, mid, _, resumed, rest⟩ := at_bind h
    have first := initial start resumed
  case' h_2 =>
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    have rest := h
    have first : Effect Tracked Tracked env ans n s n s := .refl
  all_goals
    obtain ⟨seen, current, i, read, proceed⟩ := at_bind rest
    obtain ⟨rfl, rfl, rfl⟩ := at_get read
    split at proceed
    case' h_2 =>
      simp only [Bool.false_eq_true, ↓reduceIte] at proceed
      obtain ⟨_, rfl, rfl⟩ := at_pure proceed
      exact regular first
    rename_i receiver waiting
    simp only [↓reduceIte] at proceed
    obtain ⟨_, _, _, read, proceed⟩ := at_bind proceed
    obtain ⟨rfl, rfl, rfl⟩ := at_get read
    have current := first.next pre
    split at proceed
    · rename_i closed
      obtain ⟨_,_,_,_,state⟩ := current
      exact first.trans (discard ⟨state.outside,closed,_,waiting⟩ proceed)
    obtain ⟨_, _, _, loop, proceed⟩ := at_bind proceed
    have kept := first.trans (read_loop drain current loop)
    obtain ⟨_, _, _, read, finish⟩ := at_bind proceed
    obtain ⟨rfl,rfl,rfl⟩ := at_get read
    split at finish <;> split at finish
    all_goals
      first
      | obtain ⟨_, rfl, rfl⟩ := at_pure finish
        exact regular kept
      | obtain ⟨rfl,rfl⟩ := at_modify finish
        exact kept.trans (.quiet rfl rfl rfl rfl (fun _ _ _ _ k =>
          .inl ⟨k.config,k.outside,k.written,k.phase⟩))

private theorem cannot_restart (shut : Shut s)
    (h : At ans n receiveHandshake env s u t m) : Effect Total Total env ans n s m t := by
  obtain ⟨outside,closed,r,stage⟩ := shut
  unfold receiveHandshake at h
  obtain ⟨_,_,_,read,h⟩ := at_bind h
  obtain ⟨rfl,rfl,rfl⟩ := at_get read
  simp only [stage, Bool.false_eq_true, ↓reduceIte] at h
  obtain ⟨_,_,_,read,h⟩ := at_bind h
  obtain ⟨rfl,rfl,rfl⟩ := at_get read
  simp only [stage, ↓reduceIte] at h
  obtain ⟨_,_,_,read,h⟩ := at_bind h
  obtain ⟨rfl,rfl,rfl⟩ := at_get read
  rw [ite_eq_left closed] at h
  exact discard ⟨outside, closed, _, stage⟩ h

include drain in
public theorem continue_effect (pre : Possible Total s)
    (h : At ans n continueHandshake env s u t m) : Effect Total Total env ans n s m t := by
  obtain ⟨cfg, past, raw, out, old⟩ := pre
  have pos : s.received.messagePosition = .outside := old.elim Tracked.outside And.left
  unfold continueHandshake at h
  obtain ⟨_, _, _, read, h⟩ := at_bind h
  obtain ⟨rfl,rfl,rfl⟩ := at_get read
  simp only [State.inMessage, pos, Bool.false_eq_true, ↓reduceIte] at h
  by_cases shut : Shut s
  · exact cannot_restart shut h
  have live : Effect Total Tracked env ans n s n s :=
    .quiet rfl rfl rfl rfl (fun _ _ _ _ p => p.resolve_right shut)
  exact live.trans (receive_tracked drain ⟨cfg,past,raw,out,old.resolve_right shut⟩ h)

end TlsAuthentication.Targets.Recorder
