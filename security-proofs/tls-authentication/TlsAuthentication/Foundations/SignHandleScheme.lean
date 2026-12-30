module

public import TlsAuthentication.Foundations.SignHandleTerminal
import all TlsAuthentication.Foundations.SignatureTag
import all TlsAuthentication.Foundations.SignOnlineContext
import all TlsAuthentication.Signature
import all tls.Messages.Session
import all tls.Config

/-! # A fixed scheme in the terminal answer from enrollment metadata -/

namespace TlsAuthentication.Foundations.Signatures.Order.Source
open Targets Targets.Recorder Circuit Composition Experiment Online Spec.Tlsext

variable {Ω S : Type} {d : Deployment Ω S} {plan : ServicePlan S}
  {en : Enrollment Ω} {q : Resources} {a : d.Attacker} {z : Advice d}
  {u : Ω} {alg : SignatureScheme}

public theorem terminal_scheme (env : Conditional.Environment d plan en q)
    (hu : d.law.support u) (only : (d.publicInput u).cfg.signatureAlgorithms = [alg])
    (v : Supported d plan q a z) : (needed a.val.length v).tag = tag alg := by
  obtain ⟨v,hw,hit⟩ := v
  have cell := hit
  obtain ⟨fixed,_,x,run,yes,_,last,t,b,w,cap,allow,_⟩ := hit
  have trace : Recorded d plan a z v x w := ⟨hw,fixed,run,yes,last,t,b,cap⟩
  rw [needed,live,Synthesis.tape_eq _ cell run]
  have copy := policy_final env trace allow
  obtain ⟨_, _, _, _, _, _, checked, evidence⟩ := cap
  obtain ⟨cv,parsed,_,offered,_⟩ := accepts_of_evidence evidence
  obtain ⟨_, _, _, _, _, _, _, _, _, _, ⟨_, negotiated⟩, _⟩ := checked
  have mem : cv.algorithm ∈ (d.publicInput v).cfg.signatureAlgorithms := by
    change cv.algorithm ∈ (d.game.sample a v).config.signatureAlgorithms
    rw [← negotiated_offer negotiated]
    exact List.contains_iff_mem.mp offered
  obtain ⟨_,same⟩ := env.enrollment.profile
  have schemes : (d.publicInput v).cfg.signatureAlgorithms =
      (d.publicInput u).cfg.signatureAlgorithms :=
    congrArg EnrollmentProfile.schemes ((same v hw).trans (same u hu).symm)
  rw [schemes,only,List.mem_singleton] at mem
  rw [(copy.2.2 cv parsed).1,mem]

public theorem scheme_lines (env : Conditional.Environment d plan en q)
    (hu : d.law.support u) (only : (d.publicInput u).cfg.signatureAlgorithms = [alg])
    (r : Round) (pins : List Nat) :
    Available (lines r pins (live a.val.length : Supported d plan q a z → Bits))
      3 (fun v => (needed a.val.length v).tag) := by
  intro j
  obtain ⟨i,eq⟩ := constant r pins (live a.val.length : Supported d plan q a z → Bits)
    ((tag alg).testBit j.val)
  exact ⟨i,fun v => by simp only [eq,terminal_scheme env hu only v]⟩

end TlsAuthentication.Foundations.Signatures.Order.Source
