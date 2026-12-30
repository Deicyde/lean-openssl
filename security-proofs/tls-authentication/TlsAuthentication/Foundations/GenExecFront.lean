module

public import TlsAuthentication.Foundations.GenExecRoute
import all TlsAuthentication.Foundations.ReplayInput
import all TlsAuthentication.Foundations.ReplayInputBits
import all TlsAuthentication.Foundations.OfferMask

/-! # Recovering the matched first batch from a longer observation

Each real reply requires a success bit followed by a self-delimiting
byte string. An early stop in the ideal batch contradicts that bit.
Until the first batch ends, the shorter and longer routes therefore
advance through identical states, regardless of their suffixes.
-/

namespace TlsAuthentication.Foundations.Generator.Machine
open Targets Circuit Recorder.Progress

variable {Ω S : Type} {d : Deployment Ω S} {plan : ServicePlan S} {en : Enrollment Ω}
  {q : Resources} {u v : Ω} {xs : List Reply}

private theorem released_front (d : Deployment Ω S) (v : Ω) (state : Generator.State)
    {bs : Bytes} {tail : Bits} {extra : List Receipt}
    (same : ReplayInput.Same (responses false [] (offerRow 1 xs) ++ tail)
      (masked (((xs.map Prod.fst).map ticket) ++ extra)
        (released d v state (((xs.map Prod.fst).map ticket) ++ extra)) bs)) :
    responses false [] (offerRow 1 xs) = masked ((xs.map Prod.fst).map ticket)
      (released d v state ((xs.map Prod.fst).map ticket)) bs := by
  induction xs generalizing state bs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons,List.cons_append,released] at same ⊢
    split at same
    · have mismatch : true = false := same 0
      contradiction
    rename_i ok
    rw [ite_eq_right ok]
    simp only [masked,List.length_cons,Nat.succ_sub_succ,List.take_succ_cons,
      offerRow,List.map_cons,responses,answer,↓reduceIte,Bool.false_eq_true,List.drop_nil,
      List.cons_append,List.append_assoc] at same
    obtain ⟨reply,rest⟩ := ReplayInput.octetList (ReplayInput.cons same).2
    have later := ih (query d v false state (ticket x.1).move).1 (bs := bs.drop (ticket x.1).count) rest
    simp only [masked,List.length_cons,Nat.succ_sub_succ,List.take_succ_cons,
      offerRow,List.map_cons,responses,answer,↓reduceIte,Bool.false_eq_true,List.drop_nil,
      List.cons_append,List.append_assoc] at later ⊢
    rw [reply,later]

public theorem front_same (env : Conditional.Environment d plan en q)
    (hu : d.law.support u) (hv : d.law.support v)
    (demand : xs.map Prod.fst = requests (d.publicInput u).cfg)
    (state : Generator.State) {bs : Bytes} {tail : Bits}
    (same : ReplayInput.Same (Generator.sent d plan en u xs ++ tail)
      (Probe.aux d plan en v ++ masked (extended (d.publicInput v).cfg)
        (released d v state (extended (d.publicInput v).cfg)) bs)) :
    ReplayInput.Same (Generator.sent d plan en u xs)
      (supplied d plan en v (released d v state (schedule (d.publicInput v).cfg)) bs) := by
  simp only [Generator.sent,Probe.aux,List.append_assoc] at same
  obtain ⟨pub,ca,keys,more⟩ := ReplayInput.read_all env.registry hu hv same
  obtain ⟨tapes,rest⟩ := ReplayInput.octetList more
  obtain ⟨_,profile⟩ := env.enrollment.profile
  have book := ReplayInput.complete ca
    (congrArg EnrollmentProfile.approvals ((profile _ hu).trans (profile _ hv).symm))
  have aux : Probe.aux d plan en u = Probe.aux d plan en v := by
    simp only [Probe.aux,authorityInput,Deployment.game,pub,book,keys,tapes]
  rw [extended,schedule,← pub,← demand] at rest
  rw [Generator.sent,supplied,aux,schedule,← pub,← demand,released_front d v state rest]
  exact fun _ => rfl

end TlsAuthentication.Foundations.Generator.Machine
