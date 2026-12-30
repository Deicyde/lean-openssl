module

public import TlsAuthentication.Foundations.CaExecTape
public import TlsAuthentication.Foundations.CaExecResponse
import all TlsAuthentication.Foundations.AuthGeneralUniform
import all TlsAuthentication.Foundations.AuthGeneralTransfer
import all TlsAuthentication.Foundations.SignServiceIndex
import all TlsAuthentication.Foundations.SignServiceTrace
import all TlsAuthentication.Foundations.Service
import all TlsAuthentication.Foundations.Randomness
import all TlsAuthentication.Foundations.SampledAuthority
import all TlsAuthentication.Foundations.SignObsExecute
import all TlsAuthentication.Targets.Game
import all TlsAuthentication.Targets.Adversary
import all TlsAuthentication.Experiment
import all TlsAuthentication.Composition
import all Spec
import all tls.Connection.State
import all tls.Connection
import all HostComp
import all Partial

/-! # An authority-game interpreter with no private server state

The chooser and signing algorithm are fixed. The tape is independent
advice. All credential data comes from the authority game's own input.
Run the network program and drop the server history at every stop.
-/

namespace TlsAuthentication.Foundations.Authority.Machine
open Targets Composition Experiment Circuit Spec.TlsConn Signatures.Order
open Targets.Recorder (actual instrument)
variable {Ω S A : Type} {d : Deployment Ω S} {plan : ServicePlan S} {en : Enrollment Ω}
  {g : Game Ω S A} {p : PublicInput} {s : S} {tape : Bytes} {width : Nat}
  {q : Resources} {ω : Ω} {a : d.Attacker} {z : Advice d} {x : Observation}

public abbrev Signer := Bytes → Spec.Tlsext.SignatureScheme → Bytes → Bytes → Option Bytes

@[expose] public def simulatePlan (plan : ServicePlan S) (sign : Signer)
    (p : PublicInput) (cred : Key → Option Bytes) (tape : Bytes) (width : Nat) :
    Script → (Nat → Service.Slot) → Composition.Plan Call Result World
  | .stop, _ => .stop none
  | .corrupt key next, slots =>
    simulatePlan plan sign p cred tape width (next ((cred key).getD [])) slots
  | .server id packet next, slots =>
    let block := parts tape width id
    let action := ServiceRun.advance plan p (ServiceRun.indices p) id block.1 (slots id) packet
    let sent := response plan sign p cred id block.1 block.2 (slots id) packet
    simulatePlan plan sign p cred tape width (next sent) (ServiceRun.update slots id action.1)
  | .client cmd next, slots =>
    .ask cmd.call fun r =>
      if (cmd.call,r) = (Call.connect,Result.ret 1) then .stop none
      else simulatePlan plan sign p cred tape width (next r) slots

private theorem retained {srv : Server S} {mid : S} {id : Nat}
    {packet reply : Bytes} {entries : History}
    (step : plan.Step srv s id packet mid reply entries) :
    srv.credential mid = srv.credential s ∧ plan.signCoins mid = plan.signCoins s := by
  unfold ServicePlan.Step at step
  split at step
  · exact ⟨step.2.1,step.2.2.2.1⟩
  obtain ⟨rfl,_⟩ := step
  exact ⟨rfl,rfl⟩

public theorem simulate_path (honest : HonestServer g plan) (sc : Script)
    {xs : List (Call × Result)} {world : World} {pending : History} {prior : List ServerSend}
    (pub : ∀ h ∈ p.directory, ∃ der cert, p.publicCertificates[h.certificateIndex]? = some der ∧
      Spec.X509.decode der = some cert ∧
      Spec.Keys.publicKey cert.tbsCertificate.subjectPublicKeyInfo = some h.key)
    (profile : plan.profile s = p)
    (fixed : ∀ id, id < plan.slots → parts tape width id =
      (g.server.ephemeral s id,plan.signCoins s id))
    (path : Composition.Branch ((Targets.compile g.server sc s pending).plan prior) xs world) :
    Composition.Branch
      (simulatePlan plan g.server.sign p (g.server.credential s) tape width sc (plan.slot s))
      xs none := by
  induction sc generalizing s pending prior xs with
  | stop =>
    rw [Targets.compile,Schedule.plan] at path
    cases path
    exact .stop
  | corrupt key next ih =>
    rw [Targets.compile] at path
    rw [simulatePlan]
    exact ih _ profile fixed path
  | server id packet next ih =>
    obtain ⟨mid,reply,entries,eq⟩ :
        ∃ mid reply entries, g.server.receive s id packet = (mid,reply,entries) := ⟨_,_,_,rfl⟩
    have step := honest.transition _ _ _ _ _ _ eq
    obtain ⟨prof,eph,slots⟩ := ServiceRun.persistent step
    obtain ⟨keys,coins⟩ := retained step
    have l := fun hi => congrArg Prod.fst (fixed id hi)
    have r := fun hi => congrArg Prod.snd (fixed id hi)
    have action := (ServiceRun.checked_step step (profile.symm ▸ pub) l).1
    have sent := response_eq (cred := g.server.credential s) step
      (profile.symm ▸ pub) (fun _ _ => rfl) l r
    rw [profile] at action sent
    rw [Targets.compile,eq] at path
    simp only [simulatePlan,action,sent,slots]
    rw [← keys]
    exact ih reply (prof.trans profile) (by rw [eph,coins]; exact fixed) path
  | client cmd next ih =>
    rw [Targets.compile,Schedule.plan] at path
    cases path with
    | @ask _ cont r tail _ more =>
      rw [simulatePlan]
      apply Composition.Branch.ask
      by_cases cut : (cmd.call,r) = (Call.connect,Result.ret 1)
      · dsimp only at more
        rw [ite_eq_left cut] at more
        cases more
        rw [ite_eq_left cut]
        exact .stop
      rw [ite_eq_right cut]
      dsimp only at more
      rw [ite_eq_right cut] at more
      exact ih r profile fixed more

end TlsAuthentication.Foundations.Authority.Machine
