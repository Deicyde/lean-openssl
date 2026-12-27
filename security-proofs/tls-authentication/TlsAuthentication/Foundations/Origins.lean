module

public import TlsAuthentication.Foundations.OriginsHistory

/-!
# Server provenance for every adaptive schedule

The server invariant does not require a successful connection, an honest
network, or even a realizable client log. In particular it holds for the
truncated schedule at the first accepting call.
-/

namespace TlsAuthentication.Foundations
open Targets Experiment Composition Spec.TlsConn Origins

variable {Ω S A : Type} {g : Game Ω S A} {plan : ServicePlan S}

private theorem extend_script (honest : HonestServer g plan) (initial : S)
    (program : Script) (s : S) (pre : History) (log : List (Call × Result))
    (safe : Safe g.server plan initial s pre) :
    ∃ last, Safe g.server plan initial last (pre ++ history g.server program s log) := by
  induction program generalizing s pre log with
  | stop =>
    rw [history,List.append_nil]
    exact ⟨_,safe⟩
  | client cmd next ih =>
    cases log with
    | nil =>
      rw [history,List.append_nil]
      exact ⟨_,safe⟩
    | cons pair tail =>
      obtain ⟨call,r⟩ := pair
      rw [history]
      split
      · rw [List.append_nil]
        exact ⟨_,safe⟩
      have noted := safe.note (.client call r) (by simp)
        rfl (fun _ => rfl) (fun _ => rfl)
      split
      · exact ⟨_,noted⟩
      · have continued := ih r s _ tail noted
        simpa only [List.append_assoc,List.singleton_append] using continued
  | corrupt key next ih =>
    rw [history]
    have noted := safe.note (.corrupt key) (by simp)
      rfl (fun _ => rfl) (fun _ => rfl)
    have continued := ih ((g.server.credential s key).getD []) s _ log noted
    simpa only [List.append_assoc,List.singleton_append] using continued
  | server id packet next ih =>
    obtain ⟨s',reply,entries,received⟩ :
        ∃ s' reply entries, g.server.receive s id packet = (s',reply,entries) :=
      ⟨_,_,_,rfl⟩
    have sent := safe.server (honest.transition _ _ _ _ _ _ received)
    have continued := ih reply s' _ log sent
    rw [history,received]
    simpa only [List.append_assoc] using continued

/-- Every completed slot has a causal issuance witness with the initial
exchange tape. Uniqueness of the public byte streams transfers the same
exchange result to all possible descriptions of that Finished. -/
public theorem HonestServer.origins (honest : HonestServer g plan) : g.ServerOrigins := by
  intro a ω v support _
  obtain ⟨last,safe⟩ := extend_script honest (g.initial ω) (g.script a ω) (g.initial ω)
    [] v.log (start (honest.initial ω support).2)
  refine ⟨safe.single,?_,?_⟩
  · intro id peer finished
    obtain ⟨wire,issued,_⟩ := safe.issued id peer finished
    exact ⟨wire,issued⟩
  · intro id peer wire issued
    exact (safe.issued id peer (finish_mem issued)).exchange issued

end TlsAuthentication.Foundations
