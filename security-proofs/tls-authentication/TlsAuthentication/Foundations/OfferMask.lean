module

public import TlsAuthentication.Foundations.OfferSwap
import all TlsAuthentication.Foundations.DrawReal
import all TlsAuthentication.Foundations.DrawOracle
import all tls.Random
import all HostComp

/-! # The successful prefix is independent of the replacement bytes

For a fixed list of queries, run the generator once with a blank tape
to determine how many succeed. On any equally long ideal tape the exact
public response is its framed prefix followed by one failure bit per
remaining query. Setup loops are handled by the game itself.
-/

namespace TlsAuthentication.Foundations.Generator
open Targets Circuit

variable {Ω S : Type} {d : Deployment Ω S} {ω : Ω}

attribute [local irreducible] Spec.TlsConn.Rng.draw

@[expose] public def released (d : Deployment Ω S) (ω : Ω) (s : State) : List Receipt → Nat
  | [] => 0
  | x :: later =>
    let next := (query d ω false s x.move).1
    if next.stopped then 0 else released d ω next later + 1

@[expose] public def masked (rs : List Receipt) (n : Nat) (tape : Bytes) : Bits :=
  responses true tape (rs.take n) ++ List.replicate (rs.length - n) false

public theorem released_le (d : Deployment Ω S) (ω : Ω) (s : State) (rs : List Receipt) :
    released d ω s rs ≤ rs.length := by
  induction rs generalizing s with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    rw [released,List.length_cons]
    split
    · exact Nat.zero_le _
    exact Nat.succ_le_succ (ih _)

private theorem switched (d : Deployment Ω S) (ω : Ω) (s : State) (x : Receipt) :
    let real := (query d ω false s x.move).1
    let ideal := query d ω true s x.move
    ideal.1 = real ∧
    (if real.stopped then ideal.2 = [false]
     else ideal.2 = answer x true s.ideal ∧ real.ideal = s.ideal.drop x.count) := by
  obtain ⟨part,src,n,bs⟩ := x
  simp only [query, Receipt.move,answer,List.length_replicate,Id.run,pure,Pure.pure,
    Bool.false_eq_true,↓reduceIte]
  split
  · simp
  split
  · generalize (Spec.HostComp.runFrom _ _ _).snd .randomByte = bytes
    by_cases h : (decide (bytes > d.limits.bytesPerPart) || decide (n > s.ideal.length)) = true
    · simp only [h,↓reduceIte]; simp
    · simp only [ite_eq_right h]; simp
  · simp

private theorem halted (d : Deployment Ω S) (ω : Ω) (rs : List Receipt) (s : State)
    (past : Bits) (stop : s.stopped = true) :
    (((rs.map Receipt.move).map encodeRequest).foldl (advance d ω true) (s,past)).2 =
      past ++ List.replicate rs.length false := by
  induction rs generalizing past with
  | nil => simp
  | cons x xs ih =>
    have eq : advance d ω true (s,past) (encodeRequest x.move) = (s,past ++ [false]) := by
      cases s
      simp_all only [advance,query,Bool.true_or,↓reduceIte,Id.run,pure,Pure.pure]
    rw [List.map_cons,List.map_cons,List.foldl_cons,eq,ih,List.length_cons,
      List.append_assoc,List.replicate_succ]
    rfl

private theorem masked_run (d : Deployment Ω S) (ω : Ω) (rs : List Receipt)
    {s t : State} (same : Same s t) (past : Bits) :
    (((rs.map Receipt.move).map encodeRequest).foldl (advance d ω true) (t,past)).2 =
      past ++ masked rs (released d ω s rs) t.ideal := by
  induction rs generalizing s t past with
  | nil => simp [masked,released,responses]
  | cons x xs ih =>
    have eq := (query_same (d := d) (ω := ω) same x.move).1
    obtain ⟨state,ans⟩ := switched d ω t x
    have stop := eq.2.2.2.2
    rw [List.map_cons,List.map_cons,List.foldl_cons,released]
    simp only [advance,ask_eval,state,stop]
    split
    · rename_i fail
      rw [ite_eq_left fail] at ans
      rw [ans,halted _ _ _ _ _ fail,masked,List.take_zero,responses,List.nil_append,
        Nat.sub_zero,List.length_cons,List.replicate_succ,List.append_assoc]
      rfl
    · rename_i go
      rw [ite_eq_right go] at ans
      rw [ih eq,ans.1,ans.2,masked,masked,List.take_succ_cons,responses,
        List.length_cons,Nat.succ_sub_succ,List.append_assoc,List.append_assoc]

public theorem masked_test {plan : ServicePlan S} {en : Enrollment Ω}
    {g : Spec.TlsConn.Rng} {tape : Bytes} {n : Nat} (len : tape.length = n)
    (setup : (Spec.TlsConn.Rng.setup ⟨d.address,(d.publicInput ω).epoch⟩
      (d.publicInput ω).cfg).run.run (d.host ω 0) = .done g)
    (rs : List Receipt) (c : Oracle.Instruction) :
    Test d plan en ω (route (rs.map Receipt.move) c) true tape ↔
      Oracle.guess (Oracle.eval c (Probe.aux d plan en ω ++
        masked rs (released d ω {rng := g, ideal := List.replicate n 0} rs) tape)) := by
  have h := masked_run d ω rs (s := ⟨g,0,0,List.replicate n 0,false⟩)
    (t := ⟨g,0,0,tape,false⟩) ⟨rfl,rfl,rfl,by rw [List.length_replicate,len],rfl⟩
    (Probe.aux d plan en ω)
  simp only [Test,setup]
  exact iff_of_eq (congrArg (fun b => Oracle.guess (Oracle.eval c b)) h)

end TlsAuthentication.Foundations.Generator
