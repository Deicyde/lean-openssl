module

public import TlsAuthentication.Foundations.SignedAgreement
public import TlsAuthentication.Foundations.FullRecording
import all TlsAuthentication.Targets.Client
import all TlsAuthentication.Targets.Game
import all tls.Connection.State
import all Spec

/-!
# Transporting the original signature bound between complete recorders

The signature event itself requires the binding check. Agreement on that
check, the authorized key, and the signed bytes gives equality of the
event on the support, prior to taking any probabilities.
-/

namespace TlsAuthentication.Foundations.Signatures
open Targets Targets.Recorder Experiment Composition Spec.TlsConn

variable {Ω S : Type} {d : Deployment Ω S} {e : Budget} {r r' : Recorder}

@[expose] public def SecretAgreement : Prop :=
  ∀ {addr : Vector UInt8 4} {r r' : Recorder} {x : Sample} {v : Observation}
    {last last' : Spec.TlsConn.State} {t t' : Trace} {b b' : Wire} {w w' : Flight},
    Captured r addr x v last t b w → Captured r' addr x v last' t' b' w' →
    b.FromBIO v last w → b'.FromBIO v last' w' →
    firstHelloSize x.config ≤ Spec.Tlsrecord.maxPlaintextLength →
    w.before.serverHandshakeSecret = w'.before.serverHandshakeSecret

public theorem prior_iff {h : History} {w w' : Flight} (key : w.key = w'.key)
    (msg : Experiment.signedBytes w = Experiment.signedBytes w') :
    Prior h w ↔ Prior h w' := by
  unfold Prior
  rw [key,msg]

private theorem inclusion (agree : SecretAgreement) (frame : FramingSafe d)
    (rec : Recording d r) (rec' : Recording d r') {a : d.Attacker} {ω : Ω}
    (hw : d.law.support ω) :
    d.game.AtFlight r a (fun p h _ b w =>
      b.Binds w ∧ p.Allows p.cfg.host w.key ∧ ¬ Prior h w) ω →
    d.game.AtFlight r' a (fun p h _ b w =>
      b.Binds w ∧ p.Allows p.cfg.host w.key ∧ ¬ Prior h w) ω := by
  rintro ⟨v,run,ok,fresh,last,t,b,w,cap,bound,allowed,no⟩
  obtain ⟨sent,world⟩ := (acceptance_iff (p := (d.game.sample a ω).schedule) (past := [])
    (execute_iff.mp run).1).mpr ok
  obtain ⟨last',t',b',w',cap'⟩ := rec'.all a ω v sent hw run world
  have bio := rec.records a ω v sent last t b w hw run world cap
  have bio' := rec'.records a ω v sent last' t' b' w' hw run world cap'
  have bound' := (cap.agree_binding cap' bio bio').mp bound
  have key := cap.agree_key cap'
  have secret := agree cap cap' bio bio' (frame ω hw)
  have msg := cap.agree_signedBytes cap' bio bio' bound bound' secret
  refine ⟨v,run,ok,fresh,last',t',b',w',cap',bound',?_,fun prior => no ((prior_iff key msg).mpr prior)⟩
  rw [← key]
  exact allowed

public theorem bound_independent (agree : SecretAgreement) (frame : FramingSafe d)
    (rec : Recording d r) (rec' : Recording d r') :
    d.game.SignatureBound r e ↔ d.game.SignatureBound r' e := by
  unfold Game.SignatureBound
  apply forall_congr'
  intro a
  have same := d.law.probability_congr (fun ω hw =>
    Iff.intro (inclusion (a := a) agree frame rec rec' hw)
      (inclusion agree frame rec' rec hw))
  change d.law.probability _ ≤ _ ↔ d.law.probability _ ≤ _
  rw [same]

public theorem transfer (agree : SecretAgreement) (clock : d.game.Clock)
    (frame : FramingSafe d) (rec : Recording d r)
    (actualBound : d.game.SignatureBound (instrument actual) e) :
    d.game.SignatureBound r e :=
  (bound_independent agree frame (actual_recording d clock frame) rec).mp actualBound

end TlsAuthentication.Foundations.Signatures
