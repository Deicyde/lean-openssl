module

public import TlsAuthentication.Foundations.CaExecInputRows
public import TlsAuthentication.Foundations.SignServiceCircuits
import all TlsAuthentication.Foundations.SignServiceCircuits
import all TlsAuthentication.Foundations.Service
import all TlsAuthentication.Foundations.Resources
import all tls.Wire
import all tls.Wire.Presentation

/-!
# Decoding the exchange circuit in the service replay

A single responder works across all supported groups. At an issued step
the parsed client share and the service's tape supply its length bounds.
-/

namespace TlsAuthentication.Foundations.Authority.Machine
open Targets Composition Experiment Circuit Spec.TlsConn Spec.Tlsext Service Signatures.Order

variable {Ω S : Type} {d : Deployment Ω S} {plan : ServicePlan S} {en : Enrollment Ω}
  {q : Resources} {c : Cost.Code} {g : NamedGroup} {tape : Bytes}
  {slot : Slot} {draft : Draft} {srv : Server S} {s mid : S} {id : Nat}
  {packet reply : Bytes} {entries : History}

attribute [local irreducible] Channel.serverExchange

@[expose] public def readExchange : Bits → Option (Bytes × Bytes)
  | true :: bs => match readPair bs with
    | some (out,[]) => some out
    | _ => none
  | _ => none

private theorem read_exchange (value : Option (Bytes × Bytes)) :
    readExchange (Cost.optional (fun x => octets x.1 ++ octets x.2) value) = value := by
  cases value with
  | none => rfl
  | some pair =>
    obtain ⟨share,shared⟩ := pair
    have last := ServiceRun.read_octets shared []
    rw [List.append_nil] at last
    have read : readPair (octets share ++ octets shared) = some ((share,shared),[]) := by
      simp only [readPair,ServiceRun.read_octets,last,Bind.bind,Option.bind,Pure.pure]
    change readExchange (true :: (octets share ++ octets shared)) = _
    rw [readExchange,read]

@[expose] public def responder (c : Cost.Code) (g : NamedGroup) (client coins : Bytes) :
    Option (Bytes × Bytes) :=
  readExchange (c.eval (natBits g.toNat ++ octets client ++ octets coins))

@[expose] public def Responds (c : Cost.Code) : Prop :=
  ∀ g ∈ supportedGroups, ∀ client coins : Bytes, client.length < 2^16 →
    coins.length = Channel.serverWidth g →
    responder c g client coins = Channel.serverExchange g client coins

public theorem responder_of_exchange {cap : Nat} (cost : Cost.Exchange cap) :
    ∃ c : Cost.Code, c.size ≤ cap ∧ Responds c := by
  obtain ⟨_,respond,_,_,cost2,_,exchange⟩ := cost
  refine ⟨respond,cost2,?_⟩
  intro g hg client coins len width
  have ok := (exchange g hg (List.replicate (Channel.clientWidth g) 0)
    (List.length_replicate ..)).2.1
  rw [responder,ok _ _ len width,read_exchange]

public theorem responder_exists (cost : Adequate d plan en q) :
    ∃ c : Cost.Code, c.size ≤ q.endpoint ∧ Responds c :=
  responder_of_exchange cost.exchange

public theorem Responds.exchange_eq (h : Responds c) (group : g ∈ supportedGroups)
    (client : KeyShareEntry) (len : tape.length = 96) :
    responder c g client.key_exchange.items ((tape.drop 32).take (Channel.serverWidth g)) =
      Channel.serverExchange g client.key_exchange.items
        ((tape.drop 32).take (Channel.serverWidth g)) := by
  apply h g group _ _ (ServiceRun.share_size client)
  rw [List.length_take,List.length_drop,len]
  unfold Channel.serverWidth
  split <;> decide

public theorem Responds.sent (h : Responds c) (send : plan.Send srv s id slot draft reply entries) :
    ∃ offer client, Selected slot draft offer client ∧
      let coins := ((srv.ephemeral s id).drop 32).take (Channel.serverWidth draft.group)
      responder c draft.group client.key_exchange.items coins =
        Channel.serverExchange draft.group client.key_exchange.items coins := by
  obtain ⟨len,_,offer,client,selected,_⟩ := send
  exact ⟨offer,client,selected,h.exchange_eq selected.2.2.2.2.1 client len⟩

public theorem Responds.issued (h : Responds c)
    (step : plan.Step srv s id packet mid reply entries)
    (live : id < plan.slots ∧ (plan.slot s id).consumed = false)
    (chosen : plan.choose (plan.profile s) id
      {plan.slot s id with pending := (plan.slot s id).pending ++ packet} = .issue draft) :
    ∃ offer client, Selected {plan.slot s id with pending := (plan.slot s id).pending ++ packet}
      draft offer client ∧
      let coins := ((srv.ephemeral s id).drop 32).take (Channel.serverWidth draft.group)
      responder c draft.group client.key_exchange.items coins =
        Channel.serverExchange draft.group client.key_exchange.items coins := by
  unfold ServicePlan.Step at step
  rw [ite_eq_left live] at step
  have action := step.2.2.2.2.2
  rw [chosen] at action
  exact h.sent action.2

end TlsAuthentication.Foundations.Authority.Machine
