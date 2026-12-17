module

public import TlsAuthentication.Foundations.Service

/-! # Projecting a private adaptive history to the schedule and client log -/

namespace TlsAuthentication.Foundations
open Targets Experiment Composition Spec.TlsConn

variable {Ω S A : Type} {g : Game Ω S A} {plan : ServicePlan S}

private theorem client_append (left right : History) :
    clientLog (left ++ right) = clientLog left ++ clientLog right :=
  List.filterMap_append

private theorem sends_append (left right : History) :
    sends (left ++ right) = sends left ++ sends right :=
  List.filterMap_append

/-- The service transition can log a signature and a Finished, never a client call. -/
public theorem HonestServer.no_client (honest : HonestServer g plan)
    (s : S) (id : Nat) (packet : Bytes) (s' : S) (reply : Bytes) (entries : History)
    (received : g.server.receive s id packet = (s', reply, entries)) : clientLog entries = [] := by
  have step := honest.transition _ _ _ _ _ _ received
  unfold ServicePlan.Step at step
  split at step
  · obtain ⟨_, _, _, _, _, step⟩ := step
    split at step
    · rw [step.2.1]; rfl
    · rw [step.2.1]; rfl
    · rw [step.2.2.1]; rfl
    · obtain ⟨_, send⟩ := step
      obtain ⟨_, _, _, _, _, send⟩ := send
      split at send
      · rw [send.2]; rfl
      · split at send
        · rw [send.2]; rfl
        · obtain ⟨_, _, signed⟩ := send
          dsimp only at signed
          split at signed
          · rw [signed.2]; rfl
          · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, eq⟩ := signed
            rw [eq]
            rfl
  · rw [step.2.2]; rfl

/-- A branch projects to exactly its public log. When the branch accepts, the
server sends accumulated before its final client call are exactly those in
the schedule. There is no constraint on the unobserved send log at a stop. -/
public theorem history_branch (srv : Server S)
    (noClient : ∀ s id packet s' reply entries, srv.receive s id packet = (s',reply,entries) →
      clientLog entries = [])
    (program : Script) (s : S) (pending : History) (past : List ServerSend)
    {log : List (Call × Result)} {world : World}
    (branch : Branch ((compile srv program s pending).plan past) log world) :
    clientLog (history srv program s log) = log ∧
      ∀ sent, world = some sent →
        past ++ sends pending ++ sends (history srv program s log) = sent := by
  induction program generalizing s pending past log world with
  | stop =>
    rw [compile, Schedule.plan] at branch
    cases branch
    exact ⟨rfl, fun _ h => by contradiction⟩
  | client cmd next ih =>
    rw [compile, Schedule.plan] at branch
    cases branch with
    | @ask _ _ r tail w rest =>
      dsimp only at rest
      rw [history, ite_eq_right (by simp)]
      split at rest
      · rename_i accepted
        cases rest
        rw [ite_eq_left accepted]
        refine ⟨rfl, ?_⟩
        rintro _ h
        cases h
        exact List.append_nil _
      · rename_i rejected
        rw [ite_eq_right rejected]
        obtain ⟨cl, se⟩ := ih r s [] (past ++ sends pending) rest
        constructor
        · change (cmd.call, r) :: clientLog _ = _
          rw [cl]
        · intro sent hw
          have he := se sent hw
          rw [show sends [] = [] from rfl, List.append_nil] at he
          exact he
  | corrupt key next ih =>
    rw [compile] at branch
    rw [history]
    obtain ⟨cl,se⟩ := ih _ s _ past branch
    refine ⟨cl, fun sent hw => ?_⟩
    have he := se sent hw
    rw [sends_append, show sends [.corrupt key] = [] from rfl, List.append_nil] at he
    exact he
  | server id packet next ih =>
    obtain ⟨s', reply, entries, h⟩ : ∃ s' reply entries, srv.receive s id packet = (s', reply, entries) :=
      ⟨_, _, _, rfl⟩
    rw [compile, h] at branch
    rw [history, h]
    obtain ⟨cl,se⟩ := ih reply s' (pending ++ entries) past branch
    constructor
    · rw [client_append, client_append, client_append, noClient _ _ _ _ _ _ h, cl]
      rfl
    · intro sent hw
      have he := se sent hw
      rw [sends_append] at he
      rw [sends_append, sends_append, sends_append,
        show sends [.input id packet] = [] from rfl,
        show sends [.output id reply] = [] from rfl, List.nil_append, List.append_nil]
      simpa only [List.append_assoc] using he

/-- History projection is independent of any authentication or liveness claim. -/
public theorem HonestServer.projection (honest : HonestServer g plan) : g.HistoryProjection := by
  intro a ω view _ done
  have branch := (execute_iff.mp done).1
  exact history_branch g.server honest.no_client (g.script a ω) (g.initial ω) [] [] branch

end TlsAuthentication.Foundations
