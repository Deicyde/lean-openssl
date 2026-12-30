module

public import TlsAuthentication.Foundations.GenExecRoute
public import TlsAuthentication.Foundations.GenExecSize
import all TlsAuthentication.Foundations.GenExecSize
import all TlsAuthentication.Foundations.GeneratorProbe
import all TlsAuthentication.Foundations.OfferTable
import all TlsAuthentication.Foundations.Randomness
import all TlsAuthentication.Foundations.DrawOracle
import all TlsAuthentication.Foundations.DrawReplay
import all tls.Random
import all HostComp

/-!
# Observed width for a schedule including retry requests

A failed real query costs one response bit. For a successful query
use the actual draw length theorem. Neither estimate needs the entire
schedule to succeed or the initial generator to come from setup.
-/

namespace TlsAuthentication.Foundations.Generator.Machine
open Targets Circuit Spec.TlsConn

variable {Ω S : Type} {d : Deployment Ω S} {plan : ServicePlan S} {en : Enrollment Ω}
  {q : Resources} {v : Ω}

attribute [local irreducible] Rng.draw

@[expose] public def data (d : Deployment Ω S) (plan : ServicePlan S) (en : Enrollment Ω)
    (q : Resources) (v : Ω) (g : Rng) : Bits :=
  ((((extended (d.publicInput v).cfg).map Receipt.move).map encodeRequest).foldl
    (advance d v false) (⟨g,0,0,List.replicate q.draws 0,false⟩,Probe.aux d plan en v)).2

private theorem query_width (d : Deployment Ω S) (v : Ω) (s : Generator.State) (m : Oracle.Move) :
    (query d v false s m).2.length ≤ 10 * m.left.length + 4 := by
  simp only [query,Id.run,pure,Pure.pure,Bool.false_eq_true,↓reduceIte]
  split
  · simp only [List.length_cons,List.length_nil]; omega
  split
  · rename_i bs next yes
    have size : bs.length = m.left.length := draw_length (Prod.ext yes rfl)
    generalize (Spec.HostComp.runFrom _ _ _).snd .randomByte = consumed
    split
    · simp only [List.length_cons,List.length_nil]; omega
    have header := Probe.header_bound bs.length
    rw [List.length_cons,octets,vectorBits,List.length_append,Probe.raw_length]
    omega
  simp only [List.length_cons,List.length_nil]; omega

public theorem real_width (d : Deployment Ω S) (v : Ω) (s : Generator.State)
    (past : Bits) (rs : List Receipt) :
    (((rs.map Receipt.move).map encodeRequest).foldl (advance d v false) (s,past)).2.length ≤
      past.length + 10 * volume rs + 4 * rs.length := by
  induction rs generalizing s past with
  | nil => simp [volume]
  | cons x xs ih =>
    rw [List.map_cons,List.map_cons,List.foldl_cons,advance,ask_eval]
    let step := query d v false s x.move
    have head : step.2.length ≤ 10 * x.count + 4 := by
      simpa only [step,Receipt.move,List.length_replicate] using query_width d v s x.move
    have tail := ih step.1 (past ++ step.2)
    rw [List.length_append] at tail
    rw [List.length_cons,show volume (x :: xs) = x.count + volume xs from rfl]
    exact Nat.le_trans tail (by omega)

public theorem data_length (env : Conditional.Environment d plan en q)
    (hv : d.law.support v) (g : Rng) :
    (data d plan en q v g).length ≤ q.endpoint*q.endpoint := by
  obtain ⟨len,size⟩ := extended_size (env.framing v hv)
  have aux := Probe.width_bound env.cost hv
  refine Nat.le_trans (real_width d v _ _ _) (Nat.le_trans ?_ (square env.cost))
  omega

public theorem ideal_length (env : Conditional.Environment d plan en q)
    (hv : d.law.support v) (n : Nat) (bs : Bytes) :
    (Probe.aux d plan en v ++ masked (extended (d.publicInput v).cfg) n bs).length ≤
      q.endpoint*q.endpoint := by
  let rs := extended (d.publicInput v).cfg
  have pre := Probe.width_bound env.cost hv
  have bound := Offer.ideal_size (rs.take n) bs
  have parts : volume (rs.take n) + volume (rs.drop n) = volume rs := by
    rw [volume,volume,← List.sum_append,← List.map_append,List.take_append_drop]
    rfl
  have total : rs.length ≤ 431 ∧ volume rs ≤ 13824 := extended_size (env.framing v hv)
  change (Probe.aux d plan en v ++ masked rs n bs).length ≤ _
  rw [List.length_take] at bound
  rw [masked,List.length_append,List.length_append,List.length_replicate]
  exact Nat.le_trans (by omega) (square env.cost)

end TlsAuthentication.Foundations.Generator.Machine
