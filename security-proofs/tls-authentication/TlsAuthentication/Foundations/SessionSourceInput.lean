module

public import TlsAuthentication.Foundations.SessionSourceEmit
import all TlsAuthentication.Foundations.Service
import all TlsAuthentication.Targets.Game
import all tls.Wire
import all tls.Messages.Session

/-!
# Reconstructing the source from one slot's incoming requests

Run the actual choice policy on the successive buffers. At a retry, save
the first hello pair and start the next buffer from empty. At an issue,
stop immediately. The computation reads no service response or client
return value and ignores every other slot.
-/

namespace TlsAuthentication.Foundations.Origins.SessionCut.Batch
open Targets Composition Experiment Spec.TlsConn Spec.TlsClient Spec.Tlsext Spec.Tls13
open Service Channel

variable {S : Type} {plan : ServicePlan S} {srv : Server S} {st next : S}
  {id i : Nat} {slot : Slot} {d : Draft} {packet reply : Bytes} {h : History}

@[expose] public def inputs (id : Nat) (h : History) : List Bytes :=
  h.flatMap fun entry => match entry with
    | .input i bs => if i = id then [bs] else []
    | _ => []

public theorem inputs_append (id : Nat) (left right : History) :
    inputs id (left ++ right) = inputs id left ++ inputs id right :=
  List.flatMap_append

@[expose] public def walk (plan : ServicePlan S) (p : PublicInput) (id : Nat) (tape : Bytes)
    (sign : Key → SignatureScheme → Bytes → Option Bytes) :
    Slot → List Bytes → Option (Suite × Source)
  | _, [] => none
  | slot, packet :: later =>
    let now := {slot with pending := slot.pending ++ packet}
    match plan.choose p id now with
    | .reject => none
    | .buffer => walk plan p id tape sign now later
    | .retry first hrr => walk plan p id tape sign {retry := some (first,hrr)} later
    | .issue _ => build plan p id now tape sign

@[expose] public def inspect (srv : Server S) (plan : ServicePlan S) (st : S)
    (id : Nat) (packets : List Bytes) : Option (Suite × Source) :=
  walk plan (plan.profile st) id (srv.ephemeral st id)
    (fun k alg msg => (srv.credential st k).bind fun sk =>
      srv.sign sk alg msg (plan.signCoins st id))
    (plan.slot st id) packets

public theorem inspect_first {pair : Suite × Source}
    (hit : fromStep srv plan st id packet = some pair) (later : List Bytes) :
    inspect srv plan st id (packet :: later) = some pair := by
  unfold inspect
  rw [walk]
  unfold fromStep build at hit
  dsimp only at hit ⊢
  split <;> rename_i chosen <;> rw [chosen] at hit <;> try contradiction
  unfold build
  rw [chosen]
  exact hit

private theorem no_service_input (id : Nat) (send : plan.Send srv st i slot d reply h) :
    inputs id h = [] := by
  obtain ⟨_,_,_,_,_,exchange⟩ := send
  split at exchange
  · rw [exchange.2]; rfl
  split at exchange
  · rw [exchange.2]; rfl
  obtain ⟨_,_,signed⟩ := exchange
  dsimp only at signed
  split at signed
  · rw [signed.2]; rfl
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,log⟩ := signed
  rw [log]
  rfl

private theorem no_step_input (id : Nat) (step : plan.Step srv st i packet next reply h) :
    inputs id h = [] := by
  unfold ServicePlan.Step at step
  split at step
  · obtain ⟨_,_,_,_,_,action⟩ := step
    split at action
    · rw [action.2.1]; rfl
    · rw [action.2.1]; rfl
    · rw [action.2.2.1]; rfl
    exact no_service_input id action.2
  · rw [step.2.2]; rfl

public theorem inspect_later (step : plan.Step srv st i packet next reply h)
    (allowed : id < plan.slots) (active : (plan.slot next id).consumed = false)
    (later : History) :
    (plan.slot st id).consumed = false ∧
    inspect srv plan st id (inputs id ([.input i packet] ++ h ++ [.output i reply] ++ later)) =
      inspect srv plan next id (inputs id later) := by
  rw [inputs_append,inputs_append,inputs_append,no_step_input id step,
    show inputs id [.output i reply] = [] by rfl,List.append_nil,List.append_nil]
  unfold ServicePlan.Step at step
  split at step
  · rename_i enabled
    obtain ⟨profile,credential,tape,coins,others,action⟩ := step
    unfold inspect
    rw [profile,credential,tape,coins]
    by_cases same : id = i
    · subst i
      refine ⟨enabled.2,?_⟩
      rw [show inputs id [.input id packet] = [packet] by simp [inputs],List.singleton_append,walk]
      split at action
      · rename_i eq
        simp only [eq,action.2.2]
      · rw [action.2.2] at active; contradiction
      · rename_i first hrr eq
        simp only [eq,action.2.2.2]
      · rw [action.1] at active; contradiction
    · rw [others id same] at active ⊢
      rw [show inputs id [.input i packet] = [] by simp [inputs,Ne.symm same]]
      exact ⟨active,rfl⟩
  · rename_i disabled
    obtain ⟨rfl,rfl,rfl⟩ := step
    have different : i ≠ id := by
      rintro rfl
      exact disabled ⟨allowed,active⟩
    rw [show inputs id [.input i packet] = [] by simp [inputs,different]]
    exact ⟨active,rfl⟩

end TlsAuthentication.Foundations.Origins.SessionCut.Batch
