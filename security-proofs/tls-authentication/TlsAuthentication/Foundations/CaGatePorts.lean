module

public import TlsAuthentication.Foundations.CaGateCode
public import TlsAuthentication.Foundations.CaGateSigner
public import TlsAuthentication.Foundations.CaGateExchange
import all TlsAuthentication.Foundations.CaGateSigner
import all TlsAuthentication.Foundations.CaGateExchange
import all TlsAuthentication.Foundations.CaExecResponse
import all TlsAuthentication.Foundations.Resources
import all tls.Wire

/-!
# Feeding the server circuits from fixed register lists

Pack the four signing fields or the three exchange fields by wiring.
The same local circuit works on every covered input, including cases
where the response indicates failure. The final statements retain
the exact encoded output for downstream computations.
-/

namespace TlsAuthentication.Foundations.Authority.Machine
open Targets Circuit Spec.TlsConn Spec.Tlsext Signatures.Order

variable {Ω S : Type} {d : Deployment Ω S} {plan : ServicePlan S} {en : Enrollment Ω}
  {q : Resources} {c : Cost.Code} {sign : Signer} {cred : Key → Option Bytes}
  {k : Key} {alg : SignatureScheme} {g : NamedGroup} {width i : Nat} {m : Oracle.Move}
  {sk msg coins client : Bytes} {pins : List Nat} {input : Bits} {p : PublicInput}

attribute [local irreducible] Channel.serverExchange

@[expose] public def signInput (sk : Bytes) (alg : SignatureScheme) (msg coins : Bytes) : Bits :=
  octets sk ++ natBits alg.toNat ++ octets msg ++ octets coins

@[expose] public def exchangeInput (g : NamedGroup) (client coins : Bytes) : Bits :=
  natBits g.toNat ++ octets client ++ octets coins

@[expose] public def readSignature (bits : Bits) : Option Bytes :=
  ((readCredential bits).map Prod.fst).join

public theorem sign_wired {a b h r : List Nat}
    (key : a.map (wire (gates input [])) = octets sk)
    (scheme : b.map (wire (gates input [])) = natBits alg.toNat)
    (message : h.map (wire (gates input [])) = octets msg)
    (random : r.map (wire (gates input [])) = octets coins) :
    (a ++ b ++ h ++ r).map (wire (gates input [])) = signInput sk alg msg coins := by
  simp only [List.map_append,key,scheme,message,random,signInput]

public theorem exchange_wired {a b r : List Nat}
    (group : a.map (wire (gates input [])) = natBits g.toNat)
    (peer : b.map (wire (gates input [])) = octets client)
    (random : r.map (wire (gates input [])) = octets coins) :
    (a ++ b ++ r).map (wire (gates input [])) = exchangeInput g client coins := by
  simp only [List.map_append,group,peer,random,exchangeInput]

public theorem Implements.relocated_signer (h : Implements c sign cred width)
    (present : cred k = some sk) (scheme : Signatures.scheme i = some alg)
    (small : msg.length ≤ 146) (len : coins.length = width)
    (wired : pins.map (wire (gates input [])) = signInput sk alg msg coins) :
    readSignature ((relocated c pins).eval input) = sign sk alg msg coins := by
  rw [relocated_eval,wired]
  exact h k sk present i alg scheme msg coins small len

public theorem Implements.relocated_signature (h : Implements c sign cred width)
    (scheme : Signatures.scheme m.tag = some alg) (key : Source.keyAt p m.index = some k)
    (present : cred k = some sk) (small : m.left.length ≤ 146) (len : coins.length = width)
    (wired : pins.map (wire (gates input [])) = signInput sk alg m.left coins) :
    readSignature ((relocated c pins).eval input) = signature sign p cred coins m := by
  rw [h.relocated_signer present scheme small len wired]
  simp only [signature,scheme,key,present,Bind.bind,Option.bind]

public theorem Responds.relocated_responder (h : Responds c) (group : g ∈ supportedGroups)
    (small : client.length < 2^16) (len : coins.length = Channel.serverWidth g)
    (wired : pins.map (wire (gates input [])) = exchangeInput g client coins) :
    readExchange ((relocated c pins).eval input) = Channel.serverExchange g client coins := by
  rw [relocated_eval,wired]
  exact h g group client coins small len

public theorem Responds.relocated_exchange (h : Responds c) (group : g ∈ supportedGroups)
    (peer : KeyShareEntry) {tape : Bytes} (len : tape.length = 96)
    (wired : pins.map (wire (gates input [])) = exchangeInput g peer.key_exchange.items
      ((tape.drop 32).take (Channel.serverWidth g))) :
    readExchange ((relocated c pins).eval input) = Channel.serverExchange g peer.key_exchange.items
      ((tape.drop 32).take (Channel.serverWidth g)) := by
  rw [relocated_eval,wired]
  exact h.exchange_eq group peer len

@[expose] public def portPrice (n : Nat) (c : Cost.Code) :=
  4*n + Lookup.addressCost c.count.length (n+n+2) + Lookup.addressCost c.out.length (n+n+2)

public theorem port_price (cost : Adequate d plan en q) (small : c.size ≤ q.endpoint)
    (hs : ∀ j ∈ pins, j ≤ q.endpoint + 2) :
    (relocated c pins).size ≤ portPrice q.endpoint c := by
  have low := cost.traffic
  have size := cost.size.network
  exact relocated_price (by omega) hs small

/-- A single signing circuit, selected before the deployment draw, with
both its encoded result and all register costs specified. -/
public theorem signer_ports (cost : Adequate d plan en q) :
    ∃ c : Cost.Code, c.size ≤ q.endpoint ∧
      (∀ pins, (∀ j ∈ pins, j ≤ q.endpoint + 2) →
        (relocated c pins).size ≤ portPrice q.endpoint c) ∧
      ∀ u, d.law.support u →
        Implements c d.server.sign (d.server.credential (d.initial u)) en.signWidth ∧
        ∀ k sk, d.server.credential (d.initial u) k = some sk →
          ∀ i alg, Signatures.scheme i = some alg → ∀ msg coins : Bytes,
          msg.length ≤ 146 → coins.length = en.signWidth → ∀ pins : List Nat, ∀ input : Bits,
          pins.map (wire (gates input [])) = signInput sk alg msg coins →
            (relocated c pins).eval input = credentialField (d.server.sign sk alg msg coins) := by
  obtain ⟨code,small,run⟩ := cost.size.signing
  refine ⟨code,small,fun _ => port_price cost small,?_⟩
  intro u hu
  have eq (k sk) (present : d.server.credential (d.initial u) k = some sk)
      (i alg) (scheme : Signatures.scheme i = some alg) (msg coins : Bytes)
      (len : msg.length ≤ 146) (width : coins.length = en.signWidth) :
      code.eval (signInput sk alg msg coins) = credentialField (d.server.sign sk alg msg coins) :=
    run u hu k sk present i alg scheme msg coins (Nat.le_trans len (by decide +kernel)) width
  constructor
  · intro k sk present i alg scheme msg coins len width
    change readSignature (code.eval (signInput sk alg msg coins)) = _
    rw [eq k sk present i alg scheme msg coins len width,readSignature,credential_roundtrip]
    rfl
  intro k sk present i alg scheme msg coins len width pin data wired
  rw [relocated_eval,wired]
  exact eq k sk present i alg scheme msg coins len width

/-- One exchange circuit serves all supported groups. The result is
the exact pair of framed outputs or the single failure bit. -/
public theorem responder_ports (cost : Adequate d plan en q) :
    ∃ c : Cost.Code, c.size ≤ q.endpoint ∧ Responds c ∧
      (∀ pins, (∀ j ∈ pins, j ≤ q.endpoint + 2) →
        (relocated c pins).size ≤ portPrice q.endpoint c) ∧
      ∀ g ∈ supportedGroups, ∀ client coins : Bytes, client.length < 2^16 →
        coins.length = Channel.serverWidth g → ∀ pins : List Nat, ∀ input : Bits,
        pins.map (wire (gates input [])) = exchangeInput g client coins →
          (relocated c pins).eval input = Cost.optional (fun x => octets x.1 ++ octets x.2)
            (Channel.serverExchange g client coins) := by
  obtain ⟨_,code,_,_,small,_,run⟩ := cost.exchange
  have eq (g) (group : g ∈ supportedGroups) (client coins : Bytes)
      (len : client.length < 2^16) (width : coins.length = Channel.serverWidth g) :
      code.eval (exchangeInput g client coins) = Cost.optional (fun x => octets x.1 ++ octets x.2)
        (Channel.serverExchange g client coins) :=
    (run g group (List.replicate (Channel.clientWidth g) 0)
      (List.length_replicate ..)).2.1 _ _ len width
  refine ⟨code,small,?_,fun _ => port_price cost small,?_⟩
  · intro g group client coins len width
    change readExchange (code.eval (exchangeInput g client coins)) = _
    rw [eq g group client coins len width,read_exchange]
  intro g group client coins len width pin data wired
  rw [relocated_eval,wired]
  exact eq g group client coins len width

end TlsAuthentication.Foundations.Authority.Machine
