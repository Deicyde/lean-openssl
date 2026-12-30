module

public import TlsAuthentication.Foundations.OfferReplay
public import TlsAuthentication.Foundations.SeenHost
import all TlsAuthentication.Foundations.SeenHost
import all TlsAuthentication.Foundations.DrawReplay
import all TlsAuthentication.Foundations.OfferReplay
import all TlsAuthentication.Foundations.AnnotateClock
import all tls.Random
import all HostComp

/-!
# Serving two draw sequences without host randomness

Test each draw with zero counters on one fixed host. Zero random
consumption and the byte-only property make the draw independent of
host answers. This is a sufficient condition, with no assertion about
its frequency or any bound on reseeding.
-/

namespace TlsAuthentication.Foundations.Generator.Machine
open Targets Recorder.Progress Spec.TlsConn

variable {Ω S : Type} {d : Deployment Ω S} {v : Ω} {env : Spec.TlsConn.Env}
  {g next : Rng} {xs ys : List Reply}

attribute [local irreducible] Rng.draw

@[expose] public def blankHost : Spec.Answers
  | .randomByte, _ => 0
  | .clock, _ => 0

@[expose] public def Quiet (env : Spec.TlsConn.Env) : Rng → List Reply → Prop
  | _, [] => True
  | g, ((src,count),answer) :: rest =>
    ∃ next m, (g.draw env src count).run.runFrom blankHost (fun _ => 0) =
      (some (answer,next),m) ∧ m .randomByte = 0 ∧ Quiet env next rest

@[expose] public def checkQuiet (env : Spec.TlsConn.Env) : Rng → List Reply → Bool
  | _, [] => true
  | g, ((src,count),answer) :: rest =>
    match (g.draw env src count).run.runFrom blankHost (fun _ => 0) with
    | (none,_) => false
    | (some (data,next),m) =>
      decide (data = answer) && decide (m .randomByte = 0) && checkQuiet env next rest

public theorem check_quiet : checkQuiet env g xs = true ↔ Quiet env g xs := by
  induction xs generalizing g with
  | nil => simp [Quiet,checkQuiet]
  | cons head xs ih =>
    obtain ⟨⟨src,count⟩,answer⟩ := head
    rw [Quiet,checkQuiet]
    cases h : (g.draw env src count).run.runFrom blankHost (fun _ => 0) with
    | mk out m =>
      cases out with
      | none => simp
      | some pair =>
        obtain ⟨data,next⟩ := pair
        simp [ih,and_assoc]

public theorem quiet_draw {src : RandomSource} {count : Nat} {answer : Bytes} {m : Recorder.Count}
    (hit : (g.draw env src count).run.runFrom blankHost (fun _ => 0) =
      (some (answer,next),m)) (zero : m .randomByte = 0) (host : Spec.Answers) :
    (g.draw env src count).run.runFrom host (fun _ => 0) = (some (answer,next),m) := by
  apply ReplayHost.random_congr hit
  · have time := ReplayHost.only_clock (Recorder.draw_bytes env g src count)
      blankHost (fun _ => 0)
    rw [hit] at time
    exact time
  intro i lt
  omega

private theorem quiet_append {i k : Nat} {later : List Receipt}
    (positive : 0 < k) (limit : k ≤ d.limits.rounds) (ordered : i ≤ k)
    (quiet : Quiet ⟨d.address,(d.publicInput v).epoch⟩ g (xs ++ ys))
    (tail : ∀ rng, Quiet ⟨d.address,(d.publicInput v).epoch⟩ rng ys →
      ∀ j, j ≤ k → ∃ last, Served d v rng j 0 later last) :
    ∃ last, Served d v g i 0 (offerRow k xs ++ later) last := by
  induction xs generalizing g i with
  | nil => exact tail g quiet i ordered
  | cons head xs ih =>
    obtain ⟨⟨src,count⟩,answer⟩ := head
    rw [List.cons_append,Quiet] at quiet
    obtain ⟨next,m,hit,zero,rest⟩ := quiet
    obtain ⟨last,after⟩ := ih (Nat.le_refl k) rest
    have draw := quiet_draw hit zero (d.host v k)
    change ∃ last, Served d v g i 0
      (⟨k,src,count,answer⟩ :: (offerRow k xs ++ later)) last
    refine ⟨last,.ask (next := next) (m := m) positive ordered limit ?_ ?_ ?_⟩
    · simp only [ite_self]
      exact draw
    · rw [zero]
      exact Nat.zero_le _
    · rw [zero]
      exact after

public theorem quiet_served (enough : 2 ≤ d.limits.rounds)
    (quiet : Quiet ⟨d.address,(d.publicInput v).epoch⟩ g (xs ++ ys)) :
    ∃ last, Served d v g 0 0 (offerRow 1 xs ++ offerRow 2 ys) last := by
  refine quiet_append (by decide) (by omega) (Nat.zero_le _) quiet ?_
  intro rng second j before
  rw [← List.append_nil (offerRow 2 ys)]
  refine quiet_append (by decide) enough (by omega) (ys := []) ?_ ?_
  · rwa [List.append_nil]
  exact fun _ _ _ _ => ⟨_,.nil⟩

end TlsAuthentication.Foundations.Generator.Machine
