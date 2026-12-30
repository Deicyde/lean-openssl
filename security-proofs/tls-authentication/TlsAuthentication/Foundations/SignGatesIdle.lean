module

public import TlsAuthentication.Foundations.SignObsBranch
import all TlsAuthentication.Foundations.SignServiceIndex
import all TlsAuthentication.Foundations.SignGeneralQuestion
import all TlsAuthentication.Foundations.ReplayServerStep
import all TlsAuthentication.Foundations.Service
import all TlsAuthentication.Targets.Game
import all TlsAuthentication.Experiment
import all tls.Wire
import all tls.Wire.Presentation
import all tls.Messages.Session

/-!
# Idle service moves cannot return a signature

A reached signing operation uses a supported and legal algorithm.
Its tag is therefore one of the six signing tags. The public interpreter
agrees on that tag, even when several grants refer to the same key.
-/

namespace TlsAuthentication.Foundations.Signatures.Order.Observed
open Targets Circuit Authority.Lookup BitsTest
open Composition Experiment Targets.Recorder Spec.TlsConn Service

variable {S : Type} {plan : ServicePlan S} {p : PublicInput} {tape : Bytes}

private theorem reads_active {srv : Server S} {st mid : S} {id : Nat}
    {packet reply : Bytes} {entries : History}
    (step : plan.Step srv st id packet mid reply entries)
    (read : Reads srv plan st id packet) :
    (question srv plan st id packet).tag ≠ 7 := by
  rw [question,ite_eq_left read]
  obtain ⟨hi,active,draft,offer,client,share,shared,chosen,select,exchange,ordinary⟩ := read
  unfold ServicePlan.Step at step
  rw [ite_eq_left ⟨hi,active⟩] at step
  have branch := step.2.2.2.2.2
  unfold prepared at chosen
  rw [chosen] at branch
  obtain ⟨_,_,_,other,entry,sel,sent⟩ := branch
  obtain ⟨rfl,rfl⟩ := ReplayServer.selected_unique select sel
  rw [exchange] at sent
  dsimp only at sent
  rw [ite_eq_right ordinary] at sent
  obtain ⟨suite,neg,_⟩ := sent
  obtain ⟨_,_,sh,_,hello,_,_,_,_,_,_,_,_,pick,_⟩ := neg
  obtain ⟨_,offerEq,_,_,_,_,clientEq,_,supported,legal,_⟩ := select
  have ok := tag_correct supported legal
  unfold instruction
  simp only [prepared,chosen,offerEq,Option.bind_eq_bind,Option.bind_some,clientEq,
    exchange,hello,pick]
  change tag draft.algorithm ≠ 7
  intro bad
  rw [bad] at ok
  cases ok

public theorem idle_none {srv : Server S} {st mid : S} {id : Nat}
    {packet reply : Bytes} {entries : History}
    (step : plan.Step srv st id packet mid reply entries)
    (pub : ∀ h ∈ p.directory, ∃ der cert, p.publicCertificates[h.certificateIndex]? = some der ∧
      Spec.X509.decode der = some cert ∧
      Spec.Keys.publicKey cert.tbsCertificate.subjectPublicKeyInfo = some h.key)
    (profile : plan.profile st = p)
    (fixed : id < plan.slots → tape = srv.ephemeral st id) (tail : Bits)
    (skip : (ServiceRun.advance plan p (ServiceRun.indices p) id tape
      (plan.slot st id) packet).2 = idle) :
    (decode (response entries ++ tail)).1 = none := by
  have same := ServiceRun.checked_step step (profile.symm ▸ pub) fixed
  rw [profile] at same
  have tagEq := same.2.1
  rw [skip] at tagEq
  have no : ¬ Reads srv plan st id packet := fun read => reads_active step read tagEq.symm
  rw [idle_response step no]
  rfl

end TlsAuthentication.Foundations.Signatures.Order.Observed
