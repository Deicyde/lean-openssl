module

public import TlsAuthentication.Foundations.AnnotateConnect
public import TlsAuthentication.Foundations.Tracked
import all tls.Connection.State
import all tls.Connection
import all HostComp
import all Partial

/-! # A single per-call annotation, independent of the prior trace

The original step fixes the post-state. The continuation proof chooses its
chunk before quantifying over compatible histories. This order allows the
annotation to inspect only the call inputs, including the current state.
-/

namespace TlsAuthentication.Targets.Recorder
open Spec.TlsConn
open Spec (Answers)

variable {s : State} {cfg : Config} {xs : Trace} {raw out : Bytes}

private theorem restore (h : Total cfg (core s) xs raw out) (status : Status) :
    Total cfg {s with status} xs raw out := by
  rcases h with h | shut
  · exact .inl ⟨h.config,h.outside,h.written,h.phase⟩
  · exact .inr shut

private theorem save (h : Total cfg s xs raw out) (status : Status) :
    Total cfg (core {s with status}) xs raw out := by
  rcases h with h | shut
  · exact .inl ⟨h.config,h.outside,h.written,h.phase⟩
  · exact .inr shut

private def Summary (addr : Vector UInt8 4) (s : State) (ans : Answers) (chunk : Trace) : Prop :=
  ∀ (t : State) (reply : Result) (cfg : Config) (past : Trace) (consumed produced : Bytes),
    s.stage ≠ .failed → Total cfg (core s) past consumed produced →
    (Spec.TlsConn.step addr s .connect).run.run ans = .done (t,reply) → t.stage ≠ .failed →
    t.events = s.events ++ incomingEvents chunk ∧
    (∀ k, Step.action .now k ∈ chunk → k = ans .clock 0 / 10^9) ∧
    (replayDraws ⟨addr, ans .clock 0 / 10^9⟩ s.rng chunk).run ans = some t.rng ∧
    ∃ taken added, s.transport.input = taken ++ t.transport.input ∧
      t.transport.output = s.transport.output ++ added ∧
      Total cfg (core t) (past ++ chunk) (consumed ++ taken) (produced ++ added)

variable (cont : ∀ {env : Env} {ans : Answers} {n m : Count} {s t : State} {u : Unit},
    Possible Total s → At ans n continueHandshake env s u t m → Effect Total Total env ans n s m t)

include cont

private theorem summarize (addr : Vector UInt8 4) (s : State) (ans : Answers) :
    ∃ chunk, Summary addr s ans chunk := by
  by_cases possible : ∃ (t : State) (reply : Result), s.stage ≠ .failed ∧
      Possible Total (core s) ∧ (Spec.TlsConn.step addr s .connect).run.run ans = .done (t,reply) ∧
        t.stage ≠ .failed
  · obtain ⟨t,reply,started,⟨cfg,p,a,b,h⟩,run,live⟩ := possible
    rcases live_connect run started live with ⟨newStatus, rfl⟩ |
      ⟨first,last,m,n,⟨before,rfl⟩,⟨after,rfl⟩,zero,body⟩
    · refine ⟨[], ?_⟩
      intro final r c past consumed produced _ previous step _
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Spec.Partial.done.inj (run.symm.trans step))
      refine ⟨(List.append_nil _).symm, by simp, rfl, [], [], rfl,
        (List.append_nil _).symm, ?_⟩
      simp only [List.append_nil]
      exact save (restore previous newStatus) newStatus
    · obtain ⟨chunk,taken,added,events,time,random,input,output,keep⟩ :=
        cont ⟨cfg,p,a,b,restore h before⟩ body
      refine ⟨chunk, ?_⟩
      intro final r c past consumed produced _ previous step _
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Spec.Partial.done.inj (run.symm.trans step))
      refine ⟨events, time, ?_, taken, added, input, output,
        save (keep _ _ _ _ (restore previous before)) after⟩
      exact (replay_count_eq _ _ _ ans (n := fun _ => 0) (m := n) zero.symm).trans
        (congrArg Prod.fst random)
  · refine ⟨[], ?_⟩
    intro t reply cfg past consumed produced started previous run live
    exact (possible ⟨t,reply,started,⟨cfg,past,consumed,produced,previous⟩,run,live⟩).elim

/-- A single function of the address, API state and current host answers
works for every configuration and every successful, still-live connect. -/
public theorem advances_of_continue :
    ∃ ann, ∀ addr cfg, Advances addr ann (Total cfg) := by
  refine ⟨fun addr s ans => Classical.choose (summarize cont addr s ans), ?_⟩
  intro addr cfg s t reply ans past consumed produced started previous run live
  exact Classical.choose_spec (summarize cont addr s ans) t reply cfg past consumed produced
    started previous run live

end TlsAuthentication.Targets.Recorder
