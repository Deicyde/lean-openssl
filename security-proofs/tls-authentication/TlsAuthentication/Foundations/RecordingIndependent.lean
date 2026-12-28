module

public import TlsAuthentication.Foundations.PeerAgreement
import all TlsAuthentication.Targets.Client
import all TlsAuthentication.Targets.Game
import all TlsAuthentication.Experiment
import all TlsAuthentication.Composition
import all tls.Connection.State
import all Spec

/-!
# Invariance of the authentication losses under a change of recorder

Every accepted observation with an agreement witness already contains
a complete reference path. The observation's adaptive branch then
reconstructs the reference execution, even in a comparison of scores on
an implementation for which no equivalence proof is available.
-/

namespace TlsAuthentication.Foundations.Recording
open Targets Composition Experiment Spec.TlsConn

variable {Ω S : Type} {d : Deployment Ω S} {r r' : Recorder} {e : Budget}
  {a : d.Attacker} {ω : Ω} {v : Observation}

private theorem include_session (frame : FramingSafe d) (rec : Recording d r)
    (rec' : Recording d r') (hw : d.law.support ω) :
    d.game.AtFlight r a (fun p log last b w =>
      b.Binds w ∧ p.Allows p.cfg.host w.key ∧ Prior log w ∧ ¬ UniquePeer p log last w b) ω →
    d.game.AtFlight r' a (fun p log last b w =>
      b.Binds w ∧ p.Allows p.cfg.host w.key ∧ Prior log w ∧ ¬ UniquePeer p log last w b) ω := by
  rintro ⟨view,done,ok,fresh,last,t,b,w,cap,bound,allowed,prior,bad⟩
  obtain ⟨sent,world⟩ := (acceptance_iff (p := (d.game.sample a ω).schedule) (past := [])
    (execute_iff.mp done).1).mpr ok
  obtain ⟨last',t',b',w',cap'⟩ := rec'.all a ω view sent hw done world
  have bio := rec.records a ω view sent last t b w hw done world cap
  have bio' := rec'.records a ω view sent last' t' b' w' hw done world cap'
  have key := cap.agree_key cap'
  have msg := cap.agree_all_signedBytes cap' bio bio' (cap.agree_secret cap' bio bio' (frame ω hw))
  exact ⟨view,done,ok,fresh,last',t',b',w',cap',(cap.agree_binding cap' bio bio').mp bound,
    by rw [← key]; exact allowed,(Signatures.prior_iff key msg).mp prior,
    fun yes => bad ((cap.agree_peer cap' bio bio' (frame ω hw)).mpr yes)⟩

public theorem session_bound_independent (frame : FramingSafe d)
    (rec : Recording d r) (rec' : Recording d r') :
    d.game.SessionBound r e ↔ d.game.SessionBound r' e := by
  unfold Game.SessionBound
  apply forall_congr'
  intro a
  have same := d.law.probability_congr (fun ω hw =>
    Iff.intro (include_session (a := a) frame rec rec' hw) (include_session frame rec' rec hw))
  change d.law.probability _ ≤ _ ↔ d.law.probability _ ≤ _
  rw [same]

public theorem reductions (frame : FramingSafe d) (rec : Recording d r)
    (rec' : Recording d r') (bounds : Reductions d r e) : Reductions d r' e :=
  ⟨(d.game.transcript_bound_independent rec.all rec'.all rec.records rec'.records _).mp bounds.transcript,
    (d.game.authorization_bound_independent rec.all rec'.all _).mp bounds.authority,
    (Signatures.bound_independent secret_agreement frame rec rec').mp bounds.signature,
    (session_bound_independent frame rec rec').mp bounds.session⟩

private theorem copy_agreement (frame : FramingSafe d) (rec' : Recording d r')
    (hw : d.law.support ω) (branch : Branch (d.game.sample a ω).input.plan v.log v.world) :
    d.game.Agreement r a ω v → d.game.Agreement r' a ω v := by
  rintro ⟨world,last,t,b,w,cap,_,bio,bound,peer⟩
  obtain ⟨start,init,plays,events⟩ := cap.1
  have done : Composition.execute (spec d.address) (d.game.sample a ω).input = .done v :=
    execute_iff.mpr ⟨branch,run_iff.mpr ⟨start,last,init,plays,events⟩⟩
  obtain ⟨last',t',b',w',cap'⟩ := rec'.all a ω v _ hw done world
  have bio' := rec'.records a ω v _ last' t' b' w' hw done world cap'
  exact ⟨world,last',t',b',w',cap',rec'.time a ω v last' t' b' w' hw cap',bio',
    (cap.agree_binding cap' bio bio').mp bound,(cap.agree_peer cap' bio bio' (frame ω hw)).mp peer⟩

public theorem agreement_iff (frame : FramingSafe d) (rec : Recording d r)
    (rec' : Recording d r') (hw : d.law.support ω)
    (branch : Branch (d.game.sample a ω).input.plan v.log v.world) :
    d.game.Agreement r a ω v ↔ d.game.Agreement r' a ω v :=
  ⟨copy_agreement frame rec' hw branch,copy_agreement frame rec hw branch⟩

/-- This compares the two scores on a fixed implementation. It neither
bounds the score nor transfers reference security to the implementation. -/
public theorem strong_risk_eq (frame : FramingSafe d) (rec : Recording d r)
    (rec' : Recording d r') (i : Implementation) (a : d.Attacker) :
    d.game.strongRisk i r a = d.game.strongRisk i r' a := by
  apply d.law.probability_congr
  intro ω hw
  constructor
  · rintro ⟨view,done,yes,fresh,bad⟩
    exact ⟨view,done,yes,fresh,fun ok => bad
      ((agreement_iff frame rec rec' hw (execute_iff.mp done).1).mpr ok)⟩
  · rintro ⟨view,done,yes,fresh,bad⟩
    exact ⟨view,done,yes,fresh,fun ok => bad
      ((agreement_iff frame rec rec' hw (execute_iff.mp done).1).mp ok)⟩

end TlsAuthentication.Foundations.Recording
