module

public import TlsAuthentication.Foundations.SignObsPlan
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

/-! # The simulator follows the actual client up to the chosen query

At every point the simulated client log is a prefix of the recorded
one. At the end the whole log is recovered. The proof treats an
arbitrary unexamined suffix after the previous signing answers.
-/

namespace TlsAuthentication.Foundations.Signatures.Order.Observed
open Targets Circuit Authority.Lookup BitsTest
open Online (Supported live needed)

open Composition Experiment Targets.Recorder Spec.TlsConn Service
variable {Ω S A : Type} {g : Game Ω S A} {plan : ServicePlan S} {s : S}
  {p : PublicInput} {tape : Bytes} {pending : History} {prior : List ServerSend}
  {xs : List (Call × Result)} {world : World}
  {d : Deployment Ω S} {a : d.Attacker} {z : Advice d} {en : Enrollment Ω}
  {q : Resources} {ω : Ω} {x : Observation}


@[expose] public def Matches (p : PublicInput) (xs : List (Call × Result))
    (rs : List Row) (n : Nat) (prog : Composition.Plan Call Result Oracle.Move) :=
  ∃ ys op, Composition.Branch prog ys op ∧ ys <+: xs ∧
    Source.Same p op (nextMove rs idle n) ∧ (rs.length ≤ n → ys = xs)

private theorem empty {n : Nat} : Matches p [] [] n (.stop idle) :=
  ⟨[],idle,.stop,List.prefix_rfl,by simp [nextMove,Source.Same.refl],fun _ => rfl⟩

private theorem now {op : Oracle.Move} {r : Row} {rs : List Row}
    (same : Source.Same p op r.1) : Matches p xs (r::rs) 0 (.stop op) :=
  ⟨[],op,.stop,⟨xs,rfl⟩,same,by simp⟩

private theorem later {prog : Composition.Plan Call Result Oracle.Move} {n : Nat}
    {r : Row} {rs : List Row} (ok : Matches p xs rs n prog) :
    Matches p xs (r :: rs) (n+1) prog := by
  obtain ⟨ys,m,br,sub,same,last⟩ := ok
  exact ⟨ys,m,br,sub,same,fun h => last (Nat.le_of_succ_le_succ h)⟩

private theorem issue {cmd : Call} {cont : Result → Composition.Plan Call Result Oracle.Move}
    {r : Result} {rs : List Row} {n : Nat}
    (ok : Matches p xs rs n (cont r)) :
    Matches p ((cmd,r)::xs) (skip::rs) (n+1) (.ask cmd cont) := by
  obtain ⟨ys,m,br,⟨rest,eq⟩,same,last⟩ := ok
  exact ⟨_,m,.ask br,⟨rest,by rw [List.cons_append,eq]⟩,same,
    fun h => congrArg (List.cons _) (last (Nat.le_of_succ_le_succ h))⟩

public theorem prefix_matches (honest : HonestServer g plan) (sc : Script)
    (pub : ∀ h ∈ p.directory, ∃ der cert, p.publicCertificates[h.certificateIndex]? = some der ∧
      Spec.X509.decode der = some cert ∧
      Spec.Keys.publicKey cert.tbsCertificate.subjectPublicKeyInfo = some h.key) (profile : plan.profile s = p)
    (fixed : ∀ i, i < plan.slots → ServiceRun.chunk tape i = g.server.ephemeral s i)
    (path : Composition.Branch ((Targets.compile g.server sc s pending).plan prior) xs world)
    (n : Nat) (rest : Bits) :
    let rs := rows g.server plan sc s xs
    Matches p xs rs n (prefixPlan plan p tape sc (plan.slot s) n (replies rs n ++ rest)) := by
  induction sc generalizing s pending prior xs n rest with
  | stop =>
    rw [Targets.compile,Schedule.plan] at path
    cases path
    exact empty
  | corrupt key next ih =>
    rw [Targets.compile] at path
    simp only [rows,prefixPlan]
    cases n with
    | zero =>
      rw [ite_eq_left rfl]
      apply now
      rw [profile]
      exact reveal_correct _ _ _
    | succ n =>
      simp only [Nat.succ_ne_zero,↓reduceIte,Nat.add_sub_cancel,replies,
        List.take_succ_cons,List.flatMap_cons,List.append_assoc,decode_disclose]
      exact later (ih _ profile fixed path n rest)
  | server id packet next ih =>
    obtain ⟨mid,reply,entries,eq⟩ :
        ∃ mid reply entries, g.server.receive s id packet = (mid,reply,entries) := ⟨_,_,_,rfl⟩
    have step := honest.transition _ _ _ _ _ _ eq
    obtain ⟨prof,eph,slots⟩ := ServiceRun.persistent step
    have action := ServiceRun.checked_step step (profile.symm ▸ pub) (fixed id)
    rw [profile] at action
    rw [Targets.compile,eq] at path
    simp only [rows,eq,prefixPlan]
    cases n with
    | zero =>
      rw [ite_eq_left rfl]
      exact now action.2
    | succ n =>
      have answer := service_bytes step (fixed id)
        (replies (rows g.server plan (next reply) mid xs) n ++ rest)
      rw [profile] at answer
      simp only [Nat.succ_ne_zero,↓reduceIte,Nat.add_sub_cancel,replies,
        List.take_succ_cons,List.flatMap_cons,List.append_assoc,decode_response]
      unfold replies at answer
      rw [action.1,slots,answer]
      exact later (ih reply (prof.trans profile) (by rw [eph]; exact fixed) path n rest)
  | client cmd next ih =>
    rw [Targets.compile,Schedule.plan] at path
    cases path with
    | @ask _ cont r tail _ more =>
      simp only [rows,prefixPlan]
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
        exact ih r profile fixed more n rest

end TlsAuthentication.Foundations.Signatures.Order.Observed
