module

public import TlsAuthentication.Foundations.SignGatesPlan
public import TlsAuthentication.Foundations.SignGatesIdle
public import TlsAuthentication.Foundations.SignGatesStep
public import TlsAuthentication.Foundations.SignGatesUniform
import all TlsAuthentication.Foundations.SignObsBranch
import all TlsAuthentication.Foundations.SignServiceRouting
import all TlsAuthentication.Foundations.SignServiceIndex
import all TlsAuthentication.Foundations.SignServiceTrace
import all TlsAuthentication.Foundations.SignGeneralScript
import all TlsAuthentication.Foundations.SignGeneralWires
import all TlsAuthentication.Foundations.SignGeneralQuestion
import all TlsAuthentication.Foundations.Service
import all TlsAuthentication.Targets.Game
import all TlsAuthentication.Targets.Adversary
import all TlsAuthentication.Experiment
import all Spec

/-! # Replaying arbitrary signing prefixes using the three public service components -/

namespace TlsAuthentication.Foundations.Signatures.Order.Observed
open Targets Circuit Authority.Lookup BitsTest
open Online (Supported live needed)

open Composition Experiment Targets.Recorder Spec.TlsConn Service
variable {Ω S A : Type} {g : Game Ω S A} {plan : ServicePlan S} {s : S}
  {p : PublicInput} {tape : Bytes} {pending : History} {prior : List ServerSend}
  {xs : List (Call × Result)} {world : World}
  {d : Deployment Ω S} {a : d.Attacker} {z : Advice d} {en : Enrollment Ω}
  {q : Resources} {ω : Ω} {x : Observation}


open Authority.Machine

public theorem question_matches {codes : Components} (ex : Responds codes.exchange) (honest : HonestServer g plan) (sc : Script)
    (pub : ∀ h ∈ p.directory, ∃ der cert, p.publicCertificates[h.certificateIndex]? = some der ∧
      Spec.X509.decode der = some cert ∧
      Spec.Keys.publicKey cert.tbsCertificate.subjectPublicKeyInfo = some h.key) (profile : plan.profile s = p)
    (fixed : ∀ i, i < plan.slots → ServiceRun.chunk tape i = g.server.ephemeral s i)
    (path : Composition.Branch ((Targets.compile g.server sc s pending).plan prior) xs world)
    (sizes : ∀ i, i < plan.slots → (g.server.ephemeral s i).length = 96)
    (agree : ∀ i slot packet,
      (i,slot,packet) ∈ ServiceRun.visits plan p (ServiceRun.advice p) (g.server.ephemeral s)
        (plan.slot s) ((ServiceRun.serviceRows g.server plan sc s xs).map Prod.fst) →
      i < plan.slots → slot.consumed = false →
      Routes codes plan p i {slot with pending := slot.pending ++ packet} (g.server.ephemeral s i))
    (n : Nat) (rest : Bits) :
    let rs := rows g.server plan sc s xs
    Matches p xs rs n (questionPlan (publicStep codes plan.slots p) p tape sc (plan.slot s) n (replies rs n ++ rest)) := by
  induction sc generalizing s pending prior xs n rest with
  | stop =>
    rw [Targets.compile,Schedule.plan] at path
    cases path
    exact empty
  | corrupt key next ih =>
    rw [Targets.compile] at path
    simp only [ServiceRun.serviceRows] at agree
    simp only [rows,questionPlan]
    cases n with
    | zero =>
      rw [ite_eq_left rfl]
      apply now
      rw [profile]
      exact reveal_correct _ _ _
    | succ n =>
      simp only [Nat.succ_ne_zero,↓reduceIte,Nat.add_sub_cancel,replies,
        List.take_succ_cons,List.flatMap_cons,List.append_assoc,decode_disclose]
      exact later (ih _ profile fixed path sizes agree n rest)
  | server id packet next ih =>
    obtain ⟨mid,reply,entries,eq⟩ :
        ∃ mid reply entries, g.server.receive s id packet = (mid,reply,entries) := ⟨_,_,_,rfl⟩
    have step := honest.transition _ _ _ _ _ _ eq
    obtain ⟨prof,eph,slots⟩ := ServiceRun.persistent step
    have action := ServiceRun.checked_step step (profile.symm ▸ pub) (fixed id)
    rw [profile] at action
    have advance := ServiceRun.step_eq step
    rw [profile] at advance
    simp only [ServiceRun.serviceRows,eq,List.map_cons,ServiceRun.visits,advance,slots] at agree
    have curr := agree id (plan.slot s id) packet List.mem_cons_self
    have copy := public_step (codes := codes) (plan := plan) (id := id) (tape := ServiceRun.chunk tape id)
      (p := p) (slot := plan.slot s id) (packet := packet) ex
      (fun hi => by rw [fixed id hi]; exact sizes id hi)
      (fun hi free => by rw [fixed id hi]; exact curr hi free)
    obtain ⟨saved,move,continuation⟩ := copy
    rw [Targets.compile,eq] at path
    simp only [rows,eq,questionPlan]
    cases n with
    | zero =>
      rw [ite_eq_left rfl]
      rw [move]
      exact now action.2
    | succ n =>
      have answer := service_bytes step (fixed id)
        (replies (rows g.server plan (next reply) mid xs) n ++ rest)
      rw [profile] at answer
      simp only [Nat.succ_ne_zero,↓reduceIte,Nat.add_sub_cancel,replies,
        List.take_succ_cons,List.flatMap_cons,List.append_assoc,decode_response]
      unfold replies at answer
      have yes := continuation (decode (response entries ++
          (replies (rows g.server plan (next reply) mid xs) n ++ rest))).1
        (fun skip => idle_none step pub profile (fixed id) _ (move.symm.trans skip))
      unfold replies at yes
      rw [saved,action.1,slots,yes,answer]
      apply later
      apply ih reply (prof.trans profile) (by rw [eph]; exact fixed) path
        (by rw [eph]; exact sizes) _ n rest
      rw [eph]
      exact fun _ _ _ mem => agree _ _ _ (List.mem_cons_of_mem _ mem)
  | client cmd next ih =>
    rw [Targets.compile,Schedule.plan] at path
    cases path with
    | @ask _ cont r tail _ more =>
      simp only [rows,questionPlan]
      cases n with
      | zero =>
        rw [ite_eq_left rfl]
        split <;> exact now (Source.Same.refl _ _)
      | succ n =>
        rw [ite_eq_right (Nat.succ_ne_zero _)]
        by_cases cut : (cmd.call,r) = (Call.connect,Result.ret 1)
        · dsimp only at more
          rw [ite_eq_left cut] at more
          cases more
          rw [ite_eq_left (Or.inr cut)]
          apply issue
          rw [ite_eq_left cut]
          exact empty
        have pass : ¬ (cmd.call ≠ cmd.call ∨ (cmd.call,r) = (Call.connect,Result.ret 1)) :=
          fun e => cut (e.resolve_left (fun ne => ne rfl))
        rw [ite_eq_right pass]
        apply issue
        dsimp only at more ⊢
        rw [ite_eq_right cut] at more ⊢
        simp only [ServiceRun.serviceRows,ite_eq_right pass] at agree
        exact ih r profile fixed more sizes agree n rest

end TlsAuthentication.Foundations.Signatures.Order.Observed
