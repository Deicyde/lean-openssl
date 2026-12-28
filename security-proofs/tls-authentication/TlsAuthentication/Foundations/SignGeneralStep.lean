module

public import TlsAuthentication.Foundations.SignatureTrace
public import TlsAuthentication.Foundations.ReplayServer
import all TlsAuthentication.Foundations.Service
import all tls.Wire
import all tls.Wire.Presentation

/-!
# Which service transition can read a signing tape?

The decision uses the public plan and the independent ephemeral advice.
It precedes the signing result and therefore includes a failed signature
attempt. Retry, rejection, and failure of exchange consume no signing block.
-/

namespace TlsAuthentication.Foundations.Signatures.Order
open Targets Experiment Service Spec.TlsConn Spec.TlsClient Spec.Tlsext

variable {S : Type} {srv : Server S} {plan : ServicePlan S} {s u s' u' : S}
  {id : Nat} {packet reply reply' : Bytes} {log log' : History}

@[expose] public def prepared (plan : ServicePlan S) (s : S) (id : Nat) (packet : Bytes) :
    Slot := {plan.slot s id with pending := (plan.slot s id).pending ++ packet}

@[expose] public def Reads (srv : Server S) (plan : ServicePlan S) (s : S)
    (id : Nat) (packet : Bytes) : Prop :=
  id < plan.slots ∧ (plan.slot s id).consumed = false ∧
  ∃ draft offer client share shared,
    plan.choose (plan.profile s) id (prepared plan s id packet) = .issue draft ∧
    Selected (prepared plan s id packet) draft offer client ∧
    Channel.serverExchange draft.group client.key_exchange.items
      (((srv.ephemeral s id).drop 32).take (Channel.serverWidth draft.group)) =
      some (share,shared) ∧
    (srv.ephemeral s id).take 32 ≠ helloRetryRequestRandom.toList

public structure Sync (srv : Server S) (plan : ServicePlan S) (s u : S) : Prop where
  profile : plan.profile s = plan.profile u
  credential : srv.credential s = srv.credential u
  ephemeral : ∀ i, i < plan.slots → srv.ephemeral s i = srv.ephemeral u i
  slots : ∀ i, i < plan.slots → plan.slot s i = plan.slot u i

public theorem Sync.reads (rel : Sync srv plan s u) :
    Reads srv plan s id packet ↔ Reads srv plan u id packet := by
  by_cases hi : id < plan.slots
  · simp only [Reads,prepared,rel.slots id hi,rel.profile,rel.ephemeral id hi]
  · simp only [Reads,hi,false_and]

private def fixed (plan : ServicePlan S) (coins : Bytes) : ServicePlan S :=
  {plan with signCoins := fun _ _ => coins}

private theorem mask (action : plan.Step srv s id packet s' reply log) (coins : Bytes)
    (same : Reads srv plan s id packet → coins = plan.signCoins s id) :
    (fixed plan coins).Step srv s id packet s' reply log := by
  unfold ServicePlan.Step at action ⊢
  simp only [fixed]
  split at action
  · rename_i active
    rw [ite_eq_left active]
    obtain ⟨prof,cred,eph,_,slots,chosen⟩ := action
    refine ⟨prof,cred,eph,trivial,slots,?_⟩
    split at chosen
    · rename_i eq
      rw [eq]
      exact chosen
    · rename_i eq
      rw [eq]
      exact chosen
    · rename_i eq
      rw [eq]
      exact chosen
    · rename_i draft eq
      rw [eq]
      refine ⟨chosen.1,?_⟩
      obtain ⟨_,a⟩ := chosen
      unfold ServicePlan.Send at a ⊢
      dsimp only at a ⊢
      obtain ⟨len,reg,offer,client,sel,x⟩ := a
      refine ⟨len,reg,offer,client,sel,?_⟩
      split at x
      · exact x
      · rename_i share shared ex
        split at x
        · rename_i reserved
          rw [ite_eq_left reserved]
          exact x
        · rename_i regular
          have yes : Reads srv plan s id packet :=
            ⟨active.1,active.2,draft,offer,client,share,shared,eq,sel,ex,regular⟩
          rw [ite_eq_right regular, same yes]
          exact x
  · rename_i inactive
    rw [ite_eq_right inactive]
    exact action

/-- Compare the genuine service steps by masking all unrequested coins
in both transition proofs. This leaves both concrete transitions intact. -/
public theorem Sync.step (rel : Sync srv plan s u)
    (x : plan.Step srv s id packet s' reply log)
    (y : plan.Step srv u id packet u' reply' log')
    (coins : Reads srv plan s id packet → plan.signCoins s id = plan.signCoins u id) :
    reply = reply' ∧ log = log' ∧ Sync srv plan s' u' := by
  let p := fixed plan (plan.signCoins s id)
  have init : ReplayServer.Agree srv p s u :=
    ⟨rel.profile,rel.credential,rel.ephemeral,fun _ _ => rfl,rel.slots⟩
  obtain ⟨same,history,advance⟩ := init.step (mask x _ (fun _ => rfl))
    (mask y _ (fun h => coins (rel.reads.mpr h)))
  exact ⟨same,history,advance.profile,advance.credential,advance.ephemeral,advance.slots⟩

public theorem read_consumes (x : plan.Step srv s id packet s' reply log)
    (read : Reads srv plan s id packet) : (plan.slot s' id).consumed = true := by
  obtain ⟨hi,live,draft,_,_,_,_,eq,_⟩ := read
  unfold ServicePlan.Step at x
  rw [ite_eq_left ⟨hi,live⟩] at x
  have action := x.2.2.2.2.2
  unfold prepared at eq
  rw [eq] at action
  rw [action.1]

public theorem preserves_consumed (x : plan.Step srv s id packet s' reply log)
    {j : Nat} (used : (plan.slot s j).consumed = true) : (plan.slot s' j).consumed = true := by
  unfold ServicePlan.Step at x
  split at x
  · rename_i active
    have ne : j ≠ id := by rintro rfl; exact Bool.noConfusion (used.symm.trans active.2)
    rw [x.2.2.2.2.1 j ne,used]
  · rw [x.1,used]

public theorem coins_unchanged (x : plan.Step srv s id packet s' reply log) :
    plan.signCoins s' = plan.signCoins s := by
  unfold ServicePlan.Step at x
  split at x
  · exact x.2.2.2.1
  · rw [x.1]

end TlsAuthentication.Foundations.Signatures.Order
