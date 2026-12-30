module

public import TlsAuthentication.Foundations.GenExecRoute
import all TlsAuthentication.Foundations.ReplayInputBits
import all TlsAuthentication.Foundations.ReplayServer
import all TlsAuthentication.Foundations.OfferRead

/-! # Reading both batches of the generator route

Blanking the stored answers preserves the part, source and length of
every request. A matching ideal transcript must answer every request
successfully, so the decoded events agree through the entire retry.
-/

namespace TlsAuthentication.Foundations.Generator.Machine
open Targets Composition Experiment Circuit Spec.TlsConn Recorder.Progress
open Origins.ShareCases (replay)

variable {Ω S : Type} {d : Deployment Ω S} {plan : ServicePlan S} {en : Enrollment Ω}
  {q : Resources} {u v : Ω} {xs ys : List Reply} {n : Nat} {bs : Bytes} {cfg : Config}

private def blank (r : Receipt) : Receipt := {r with answer := []}

private theorem blank_both (demand : xs.map Prod.fst = requests cfg)
    (extra : ys.map Prod.fst = retrySchedule cfg) :
    extended cfg = (offerRow 1 xs ++ offerRow 2 ys).map blank := by
  rw [extended,schedule,← demand,← extra]
  simp only [offerRow,List.map_append,List.map_map]
  rfl

public theorem volume_both (demand : xs.map Prod.fst = requests cfg)
    (extra : ys.map Prod.fst = retrySchedule cfg) :
    volume (offerRow 1 xs ++ offerRow 2 ys) = volume (extended cfg) := by
  rw [blank_both demand extra,volume,volume,List.map_map]
  rfl

private theorem decode_blanks {rs : List Receipt}
    (same : ReplayInput.Same (responses false [] rs) (masked (rs.map blank) n bs)) :
    rs.length ≤ n ∧ rs.map Receipt.event = (replay bs (rs.map blank)).map Receipt.event := by
  induction rs generalizing n bs with
  | nil => exact ⟨Nat.zero_le _,rfl⟩
  | cons r rs ih =>
    cases n with
    | zero =>
      have mismatch : true = false := same 0
      contradiction
    | succ n =>
      simp only [masked,List.map_cons,List.length_cons,Nat.succ_sub_succ,List.take_succ_cons,
        responses,answer,↓reduceIte,Bool.false_eq_true,List.drop_nil,List.cons_append,
        List.append_assoc] at same
      obtain ⟨reply,rest⟩ := ReplayInput.octetList (ReplayInput.cons same).2
      obtain ⟨len,eq⟩ := ih (n := n) (bs := bs.drop r.count) rest
      refine ⟨Nat.succ_le_succ len,?_⟩
      rw [List.map_cons,List.map_cons,replay,List.map_cons,eq,Receipt.event,reply]
      rfl

public theorem decode_both (env : Conditional.Environment d plan en q)
    (hu : d.law.support u) (hv : d.law.support v)
    (demand : xs.map Prod.fst = requests (d.publicInput u).cfg)
    (extra : ys.map Prod.fst = retrySchedule (d.publicInput u).cfg)
    (same : ReplayInput.Same
      (Probe.aux d plan en u ++ responses false [] (offerRow 1 xs ++ offerRow 2 ys))
      (Probe.aux d plan en v ++ masked (extended (d.publicInput v).cfg) n bs)) :
    d.publicInput u = d.publicInput v ∧ serviceTape d plan u = serviceTape d plan v ∧
      (xs ++ ys).map event = (replay bs (extended (d.publicInput v).cfg)).map Receipt.event := by
  simp only [Probe.aux,List.append_assoc] at same
  obtain ⟨profile,_,more⟩ := env.registry.replay_prefix hu hv same
  obtain ⟨tapes,tail⟩ := ReplayInput.octetList more
  refine ⟨profile,tapes,?_⟩
  rw [← profile,blank_both demand extra] at tail ⊢
  rw [← (decode_blanks tail).2]
  simp only [offerRow,List.map_append,List.map_map]
  rfl

public theorem count_both (env : Conditional.Environment d plan en q)
    (hu : d.law.support u) (hv : d.law.support v)
    (demand : xs.map Prod.fst = requests (d.publicInput u).cfg)
    (extra : ys.map Prod.fst = retrySchedule (d.publicInput u).cfg)
    (same : ReplayInput.Same
      (Probe.aux d plan en u ++ responses false [] (offerRow 1 xs ++ offerRow 2 ys))
      (Probe.aux d plan en v ++ masked (extended (d.publicInput v).cfg) n bs)) :
    (extended (d.publicInput v).cfg).length ≤ n := by
  simp only [Probe.aux,List.append_assoc] at same
  obtain ⟨profile,_,more⟩ := env.registry.replay_prefix hu hv same
  obtain ⟨_,tail⟩ := ReplayInput.octetList more
  rw [← profile,blank_both demand extra] at tail ⊢
  rw [List.length_map]
  exact (decode_blanks tail).1

end TlsAuthentication.Foundations.Generator.Machine
