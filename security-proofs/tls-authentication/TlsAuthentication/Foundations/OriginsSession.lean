module

public import TlsAuthentication.Foundations.OriginsCollision
public import TlsAuthentication.Foundations
import all tls.Messages.Session
import all tls.Wire

/-!
# From a prior signature to a unique peer

The residual event compares two concrete message streams, service selection
and key-exchange inputs. It contains no predicate about the uniqueness of
a peer, Finished acceptance, application secrets or the existence of a signer.
Those conclusions are derived here from a particular logged operation.
-/

namespace TlsAuthentication.Foundations.Origins
open Targets Experiment Composition Spec.TlsConn Spec.Tlsext

variable {Ω S A : Type} {g : Game Ω S A} {plan : ServicePlan S} {d : Deployment Ω S}
  {en : Enrollment Ω} {h : History} {b c : Wire} {id : Nat} {peer : ServerSend}

/-- Equality of messages through CertificateVerify. This allows different
record fragmentation and does not assume equality of the two Finished messages. -/
public structure Prefix (b c : Wire) : Prop where
  first : b.clientHello = c.clientHello
  retry : b.retry.map (fun pair => (pair.1.toHandshake, pair.2)) =
    c.retry.map (fun pair => (pair.1.toHandshake, pair.2))
  server : b.serverHello.toHandshake = c.serverHello.toHandshake
  extensions : b.extensions.toHandshake = c.extensions.toHandshake
  request : b.request.map Incoming.toHandshake = c.request.map Incoming.toHandshake
  certificate : b.certificate.toHandshake = c.certificate.toHandshake
  signature : b.signature.toHandshake = c.signature.toHandshake

private theorem Prefix.hellos (p : Prefix b c) (suite : Spec.Tls13.Suite) :
    b.helloBytes suite = c.helloBytes suite ∧ b.inboundClear = c.inboundClear ∧
      (ReceivedOffer id h b ↔ ReceivedOffer id h c) := by
  obtain ⟨first,retry,server,_⟩ := p
  cases r : b.retry <;> cases r' : c.retry <;>
    simp [r,r'] at retry
  · simp [ReceivedOffer,Wire.outboundClear,Wire.inboundClear,Wire.helloBytes,
      r,r',first,server]
  · simp [ReceivedOffer,Wire.inboundClear,Wire.helloBytes,r,r',first,server,retry.1,retry.2]

private theorem Prefix.messages (p : Prefix b c) (suite : Spec.Tls13.Suite) :
    b.throughSignature suite = c.throughSignature suite ∧
      b.signedBytes suite = c.signedBytes suite ∧
      (b.finished.toHandshake = c.finished.toHandshake → b.encryptedFlight = c.encryptedFlight) := by
  have hello := (p.hellos (id := 0) (h := []) suite).1
  have request : (b.request.toList.flatMap fun m => Wire.bytes m.toHandshake) =
      (c.request.toList.flatMap fun m => Wire.bytes m.toHandshake) := by
    have req := p.request
    cases r : b.request <;> cases r' : c.request <;> simp [r,r'] at req
    · rfl
    · simp [req]
  simp only [Wire.throughSignature,Wire.signedBytes,Wire.throughCertificate,Wire.beforeCertificate,
    Wire.encryptedFlight,hello,p.extensions,request,p.certificate,p.signature]
  exact ⟨trivial,trivial,fun same => by rw [same]⟩

private theorem Prefix.issued (p : Prefix b c) (valid : b.Valid)
    (made : Issued h id peer c) (eq : b.finished.toHandshake = c.finished.toHandshake) :
    Issued h id peer b := by
  obtain ⟨_,ok,last,start,tr,pre,between,after,op,cv,reply,history,received,sid,key,parse,
    algorithm,input,output,verified,clear,ct,rest,resp,plain,protectedOk⟩ := made
  obtain ⟨hello,streams,offer⟩ := p.hellos (id := id) (h := pre) peer.beforeFinished.suite
  obtain ⟨through,signed,encrypted⟩ := p.messages peer.beforeFinished.suite
  exact ⟨valid,ok,last.trans eq.symm,start.trans hello.symm,tr.trans through.symm,pre,
    between,after,op,cv,reply,history,offer.mpr received,sid,key,by rw [p.signature]; exact parse,
    algorithm,input.trans signed.symm,output,verified,clear,ct,rest,resp,
    by rw [streams]; exact plain,by rw [encrypted eq]; exact protectedOk⟩

/-- Only local inputs are compared, with no assumption about application secrets. -/
public structure Linked (p : PublicInput) (b : Wire) (w : Flight)
    (peer : ServerSend) (c : Wire) : Prop where
  messages : Prefix b c
  name : peer.name = p.cfg.host
  offer : peer.beforeFinished.offer = w.signedSession.offer
  suite : peer.beforeFinished.suite = w.before.suite
  shared : peer.beforeFinished.sharedSecret = w.signedSession.sharedSecret

public theorem match_of_signed {p : PublicInput} {w : Flight} {op : Signing}
    {last : State} {cfg : Config}
    (evidence : Evidence cfg last w) (bound : b.Binds w)
    (allowed : p.Allows p.cfg.host w.key) (signed : Signed h op peer c)
    (key : op.key = w.key) (linked : Linked p b w peer c) : Matches p h last w b op.sid := by
  have made := signed.issued
  have suite := linked.suite
  have align : Aligned w peer := by
    refine ⟨suite,linked.shared,?_,?_⟩
    · have hello := (linked.messages.hellos (id := 0) (h := []) w.before.suite).1
      have init := made.2.2.2.1
      rw [suite,← hello] at init
      exact init.trans bound.2.2.2.2.1.symm
    · have through := (linked.messages.messages w.before.suite).1
      have tr := made.2.2.2.2.1
      rw [suite,← through] at tr
      exact tr.trans bound.2.2.2.2.2.2.2.2.1.symm
  obtain ⟨_,_,checked⟩ := evidence.flight
  obtain ⟨finish,server,client⟩ := align.agree checked.checked made.2.1
  have eq : b.finished.toHandshake = c.finished.toHandshake := by
    rw [← bound.2.2.2.1,← finish]
    exact made.2.2.1
  exact ⟨peer,linked.messages.issued bound.1 made eq,linked.name,signed.key.symm.trans key,
    allowed,linked.offer,align,finish,evidence.read.trans (congrArg some server.symm),
    evidence.write.trans (congrArg some client.symm)⟩

/-- Every prior message has an issued server session with exactly that
signature input and key. Conversely, every such issuance is a prior message. -/
public theorem prior_iff (honest : HonestServer g plan) (a : A) {ω : Ω}
    (support : g.law.support ω) (v : Observation) (w : Flight) :
    Prior (g.log a ω v) w ↔ ∃ op peer c,
      Performed g.server plan (g.initial ω) op ∧ Signed (g.log a ω v) op peer c ∧
        op.key = w.key ∧ op.input = Experiment.signedBytes w := by
  constructor
  · rintro ⟨op,mem,key,input⟩
    obtain ⟨performed,peer,c,signed,_⟩ := signed_origin honest a support v mem
    exact ⟨op,peer,c,performed,signed,key,input⟩
  · rintro ⟨op,peer,c,_,signed,key,input⟩
    exact ⟨op,signed.member,key,input⟩

/-- A signed input agrees at the hash output. What remains is to compare
the two message streams and the name and key-exchange inputs. -/
@[expose] public def Divergence (p : PublicInput) (h : History) (_ : State)
    (b : Wire) (w : Flight) : Prop :=
  b.Binds w ∧ p.Allows p.cfg.host w.key ∧
    ∃ op peer c, Signed h op peer c ∧ op.key = w.key ∧
      c.signedBytes peer.beforeFinished.suite = b.signedBytes w.before.suite ∧
        ¬ Linked p b w peer c

/-- Charge duplicates even if the client does not connect. Apart from that
explicit loss, every session failure leaves a pair of concrete signed inputs. -/
public theorem split_session (honest : HonestServer d.game plan)
    (coins : IndependentCoins d plan en) (r : Recorder) (a : d.Attacker) :
    d.law.probability (d.game.AtFlight r a fun p h last b w =>
      b.Binds w ∧ p.Allows p.cfg.host w.key ∧ Prior h w ∧ ¬ UniquePeer p h last w b) ≤
    d.law.probability (d.game.AtFlight r a Divergence) +
      ((plan.slots : Rat) * plan.slots) / ((256 : Rat)^32) := by
  refine Rat.le_trans (d.law.probability_le_add ?_)
    (Rat.add_le_add_left.mpr (repeated_random_bound coins))
  rintro ω hw separate ⟨v,done,accepted,fresh,last,t,b,w,capture,bound,allowed,prior,wrong⟩
  obtain ⟨op,peer,c,_,signed,key,input⟩ := (prior_iff honest a hw v w).mp prior
  have same := signed.input.symm.trans (input.trans bound.2.2.2.2.2.2.2.1)
  refine ⟨v,done,accepted,fresh,last,t,b,w,capture,bound,allowed,op,peer,c,signed,key,same,?_⟩
  intro linked
  exact wrong (unique_of_match honest a ω v (match_of_signed capture.2.2.2.2.2.2.2
    bound allowed signed key linked) separate)

/-- The remaining numerical session estimate, with the slot collision term
removed. This quantity is exactly the corresponding part of Advantages.link. -/
@[expose] public def sessionCost (e : Advantages) (slots shares tests : Nat) : Rat :=
  let instances : Rat := 12 * (slots : Rat) * (shares + 1 : Nat)
  e.generator + 2 * e.hash +
    instances * (e.exchange + e.schedule + (2 * (tests : Rat)) * (e.finished + e.record))

public theorem session_bound (honest : HonestServer d.game plan)
    (coins : IndependentCoins d plan en) (r : Recorder)
    (v : VerifiedImplementation d.address) (q : Resources) (e : Advantages)
    (remaining : ∀ a, d.law.probability (d.game.AtFlight r a Divergence) ≤
      sessionCost e plan.slots q.shares (attempts d.limits) +
        worst d (Meter.Overrun d q.draws)) :
    d.game.SessionBound r (budget d v plan q e) := by
  intro a
  refine Rat.le_trans (split_session honest coins r a) ?_
  have h := remaining a
  unfold budget price Advantages.link
  dsimp only
  rw [Rat.add_assoc, Rat.add_comm (_ / _ : Rat), ← Rat.add_assoc]
  exact Rat.add_le_add_right.mpr h

end TlsAuthentication.Foundations.Origins
