module

public import TlsAuthentication.Foundations.GenFullCoincideQuery
public import TlsAuthentication.Foundations.DrawSwap
import all TlsAuthentication.Foundations.GenExecWidth
import all TlsAuthentication.Foundations.DrawOracle
import all TlsAuthentication.Foundations.DrawReplay
import all tls.Random
import all HostComp

/-!
# The full comparison tape after a pure initial offer

The successful initial requests see no post-setup host randomness.
The second row therefore suffices for all remaining responses, including
the failure observations of an unsuccessful retry.
-/

namespace TlsAuthentication.Foundations.Generator.Machine
open Targets Circuit Spec.TlsConn Recorder.Progress

variable {Ω S : Type} {d : Deployment Ω S} {v w : Ω} {g h : Rng}
  {plan : ServicePlan S} {en : Enrollment Ω} {q : Resources} {xs : List Reply}

attribute [local irreducible] Rng.draw query

private theorem pure_coincides {rs : List Receipt} {part used : Nat}
    (epoch : (d.publicInput v).epoch = (d.publicInput w).epoch)
    (quiet : firstUse ⟨d.address,(d.publicInput w).epoch⟩ g rs = 0)
    (run : Served d w g part used rs h) {tape : Bytes} (space : volume rs ≤ tape.length)
    (past : Bits) :
    ((rs.map Receipt.move).map encodeRequest).foldl (advance d v false)
      (⟨g,part,used,tape,false⟩,past) =
    ((rs.map Receipt.move).map encodeRequest).foldl (advance d w false)
      (⟨g,part,used,tape,false⟩,past) := by
  induction run generalizing tape past with
  | nil => rfl
  | @ask g next last part used x xs m pos order limit draw fits more ih =>
    rw [firstUse] at quiet
    split at quiet
    · rename_i out after pure
      have draw' : (g.draw ⟨d.address,(d.publicInput v).epoch⟩ x.source x.count).run.runFrom
          (d.host v x.part) (fun op => if op = .randomByte then
            (if x.part = part then used else 0) else 0) = (some (x.answer,next),m) := by
        rw [epoch,pure,Spec.HostComp.runFrom]
        rwa [pure,Spec.HostComp.runFrom] at draw
      have same := draw
      rw [pure,Spec.HostComp.runFrom] at same
      have eq : after = next := (Prod.mk.inj (Option.some.inj (Prod.mk.inj same).1)).2
      rw [eq] at quiet
      change x.count + volume xs ≤ tape.length at space
      have enough : x.count ≤ tape.length := by omega
      have left := Generator.reply pos order limit draw' fits enough false
      have right := Generator.reply pos order limit draw fits enough false
      rw [List.map_cons,List.map_cons,List.foldl_cons,List.foldl_cons]
      simp only [advance,ask_eval,left,right]
      exact ih quiet (by rw [List.length_drop]; omega) _
    · omega

public theorem coincide (env : Conditional.Environment d plan en q)
    (hv : d.law.support v) (hw : d.law.support w)
    (seed : en.seed v = en.seed w) (init : d.initial v = d.initial w)
    (row : ∀ j, j < d.limits.bytesPerPart → d.host v 2 .randomByte j = d.host w 2 .randomByte j)
    (demand : xs.map Prod.fst = requests (d.publicInput w).cfg)
    (quiet : firstUse ⟨d.address,(d.publicInput w).epoch⟩ g (offerRow 1 xs) = 0)
    (run : Served d w g 0 0 (offerRow 1 xs) h)
    (space : volume (offerRow 1 xs) ≤ q.draws) :
    data d plan en q v g = data d plan en q w g := by
  have profile : d.publicInput v = d.publicInput w := by
    have eq := congrArg (fun x => (en.generate x).1) seed
    rwa [env.registry.sampled v hv,env.registry.sampled w hw] at eq
  have epoch := congrArg PublicInput.epoch profile
  have room : volume (offerRow 1 xs) ≤ (List.replicate q.draws (0 : UInt8)).length := by
    rwa [List.length_replicate]
  have front := pure_coincides epoch quiet run room (Probe.aux d plan en w)
  unfold data
  rw [profile,aux_eq env.registry hv hw seed init,extended,List.map_append,List.map_append,
    ← schedule_moves demand,List.foldl_append,List.foldl_append,front]
  exact congrArg Prod.snd (retry_coincides _ _ _ epoch row)

end TlsAuthentication.Foundations.Generator.Machine
