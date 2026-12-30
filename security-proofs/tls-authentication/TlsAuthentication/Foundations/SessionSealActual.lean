module

public import TlsAuthentication.Foundations.SessionSealTest
import all TlsAuthentication.Foundations.AlignDigest
import all TlsAuthentication.Foundations.Channel
import all TlsAuthentication.Targets.Game
import all TlsAuthentication.Composition
import all tls.Connection.State
import all tls.Messages.Session
import all tls.Records.Keys
import all Spec

/-!
# Specializing the charged integrity player to the actual pre-accept decision

There is no independence claim about the actual keys. The record branch
exposes the exact full input for the next comparison with the key schedule.
-/
namespace TlsAuthentication.Foundations.Origins.SessionCut.Batch
open Targets Composition Experiment Spec.TlsConn Spec.Tls13 Oracle Channel

variable {Ω S : Type} {d : Deployment Ω S} {plan : ServicePlan S}
  {en : Enrollment Ω} {q : Resources} {a : d.Attacker} {ω : Ω}

@[expose] public def material (k : Secret) : Bytes :=
  (TrafficKeys.mk k 0).key ++ (TrafficKeys.mk k 0).iv

public theorem actual {r : Recorder} (env : Conditional.Environment d plan en q)
    (records : d.game.RecordFaithful r) (hw : d.law.support ω)
    (hit : d.game.AtFlight r a Divergence ω) :
    ∃ v, Composition.execute (spec d.address) (d.game.sample a ω).input = .done v ∧
      ∃ last t b w, Captured r d.address (d.game.sample a ω) v last t b w ∧
      ∃ op peer c, Signed (d.game.log a ω v) op peer c ∧ op.sid < plan.slots ∧
        (PrefixHit b w peer c ∨ ExchangeFailed t (d.server.ephemeral (d.initial ω) op.sid) ∨
          let k := peer.beforeFinished.serverHandshakeSecret
          let tx := outgoing op.sid (d.game.log a ω v)
          ∃ pre parts p, d.game.log a ω v = pre ++ [.client .connect (.ret 1)] ∧
            parts.flatten = c.encryptedFlight ∧ parts.length ≤ maxSeals ∧
            Offered k.suite ∧ decision d.limits op.sid pre = some p ∧
            p.1 < maxSeals ∧ p ∉ tx ∧
            authenticated k.suite (TrafficKeys.mk k 0).key (TrafficKeys.mk k 0).iv p.1 p.2 ∧
            ∀ t : Selector q, t.choose tx = p →
              Eligible q.records (player parts t.last) ∧
              Selected k.suite parts t (material k) ∧
              recordForgery k.suite (player parts t.last) (material k)) := by
  obtain ⟨v,run,_,_,last,t,b,w,cap,_,_,op,peer,c,signed,_,lt,cases⟩ :=
    cover_decision env.server records hw hit
  refine ⟨v,run,last,t,b,w,cap,op,peer,c,signed,lt,cases.imp_right (fun rest =>
    rest.imp_right ?_)⟩
  rintro ⟨parts,flat,len,small,seals,n,packet,short,unused,auth,pre,eq,before,bs,after,_,stop⟩
  have found : decision d.limits op.sid pre = some (n,packet) := by
    rcases stop with ⟨reply,split,stable⟩ | ⟨split,stable⟩
    · rw [split]; exact stable reply after
    · rw [split]; exact stable after
  let k := peer.beforeFinished.serverHandshakeSecret
  have offered : Offered k.suite := issued_suite env.server a ω v signed.issued
  refine ⟨pre,parts,(n,packet),eq,flat,small,offered,found,?_,unused,auth,?_⟩
  · exact Nat.lt_of_lt_of_le short (len ▸ small)
  · intro sel same
    have paid : Selected k.suite parts sel (material k) := by
      have width : (TrafficKeys.mk k 0).key.length = k.suite.keyLen := by
        rw [TrafficKeys.key,Vector.length_toList]
      unfold Selected material
      rw [List.take_left' width,List.drop_left' width]
      refine ⟨_,seals,?_⟩
      rw [same]
      exact ⟨unused,auth⟩
    exact ⟨sel.eligible env.cost small,paid,selected_win env.cost offered small paid⟩

end TlsAuthentication.Foundations.Origins.SessionCut.Batch
