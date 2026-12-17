module

public import TlsAuthentication.Foundations.Service

/-!
# Local invariants of the service transition

No client execution or liveness premise is involved. A transition preserves the
server's long-term credentials and its per-slot exchange tape. Every log entry
comes from a successful signing call or its corresponding Finished message.
-/

namespace TlsAuthentication.Foundations
open Targets Experiment Spec.TlsConn Spec.Tlsext

variable {Ω S A : Type} {g : Game Ω S A} {plan : ServicePlan S}

/-- The service's local relation implies the original per-call server invariant.
Global ordering and uniqueness across calls are separate obligations. -/
public theorem HonestServer.serverLocal (h : HonestServer g plan) : g.server.Local := by
  refine ⟨h.credential, ?_⟩
  intro s sid packet next reply entries received
  have step := h.transition s sid packet next reply entries received
  unfold ServicePlan.Step at step
  split at step
  · obtain ⟨_, credentials, ephemeral, _, _, action⟩ := step
    refine ⟨credentials, ephemeral, ?_⟩
    split at action
    · rw [action.2.1]; simp
    · rw [action.2.1]; simp
    · rw [action.2.2.1]; simp
    obtain ⟨_, _, _, _, _, _, exchange⟩ := action
    split at exchange
    · rw [exchange.2]; simp
    split at exchange
    · rw [exchange.2]; simp
    obtain ⟨suite, _, issued⟩ := exchange
    dsimp only at issued
    split at issued
    · rw [issued.2]; simp
    rename_i output signed
    obtain ⟨sk, credential, sign⟩ := Option.bind_eq_some_iff.mp signed
    obtain ⟨cv, signature, finished, _, valid, _, _, _, outputEq, _, _, _, _,
      verify, body, _, _, _, logEq⟩ := issued
    rw [logEq]
    intro entry member
    rcases List.mem_cons.mp member with rfl | tail
    · exact ⟨rfl, verify, sk, credential, sign.trans (congrArg some outputEq.symm)⟩
    · have eq := List.mem_singleton.mp tail
      subst entry
      exact ⟨rfl, valid.2.2.2.2.2.2.2.1, body⟩
  · obtain ⟨rfl, _, rfl⟩ := step
    exact ⟨rfl, rfl, fun _ impossible => (List.not_mem_nil impossible).elim⟩

end TlsAuthentication.Foundations
