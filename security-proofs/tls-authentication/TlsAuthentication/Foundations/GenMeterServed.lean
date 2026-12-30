module

public import TlsAuthentication.Foundations.GenExecQuiet
public import TlsAuthentication.Foundations.GenMeterCore
public import TlsAuthentication.Foundations.DrawChain
import all TlsAuthentication.Foundations.DrawReplay
import all tls.Random
import all HostComp

/-!
# Silent replay of metered generator receipts

A pure draw returns the same pair under the host of the recorded call
and under the fixed blank host. Each receipt spends one unit plus its
request size. This accounts for the entire list, including part changes.
-/

namespace TlsAuthentication.Foundations.Generator.Machine
open Targets Recorder.Progress Spec.TlsConn

variable {Ω S : Type} {d : Deployment Ω S} {u : Ω} {env : Spec.TlsConn.Env}
  {g h : Rng} {part used fee : Nat} {rs : List Receipt} {xs ys : List Reply}

attribute [local irreducible] Rng.draw

public theorem quiet_prefix (pref : xs <+: ys) (ok : Quiet env g ys) : Quiet env g xs := by
  obtain ⟨more,rfl⟩ := pref
  induction xs generalizing g with
  | nil => trivial
  | cons head xs ih =>
    obtain ⟨⟨src,count⟩,answer⟩ := head
    rw [List.cons_append,Quiet] at ok
    obtain ⟨next,m,hit,zero,rest⟩ := ok
    exact ⟨next,m,hit,zero,ih rest⟩

public theorem stable_served_end
    (served : Served d u g part used rs h) (ok : Stable (d.publicInput u).epoch g fee)
    (room : fee + (rs.length + volume rs) ≤ 65536) :
    Quiet ⟨d.address,(d.publicInput u).epoch⟩ g
      (rs.map fun r => ((r.source,r.count),r.answer)) ∧
      Stable (d.publicInput u).epoch h (fee + (rs.length + volume rs)) := by
  induction served generalizing fee with
  | nil => exact ⟨trivial,ok⟩
  | @ask g next last part used x rest m _ _ _ draw _ _ ih =>
    change fee + (rest.length+1 + (x.count + volume rest)) ≤ 65536 at room
    obtain ⟨bs,after,pureEq,stableNext⟩ :=
      stable_draw (env := ⟨d.address,(d.publicInput u).epoch⟩) (n := x.count) x.source ok (by omega)
    rw [pureEq] at draw
    have both : (bs,after) = (x.answer,next) := Option.some.inj (congrArg Prod.fst draw)
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj both
    obtain ⟨quiet,done⟩ := ih stableNext (by omega)
    refine ⟨?_,?_⟩
    · rw [List.map_cons,Quiet]
      refine ⟨_,fun _ => 0,?_,rfl,quiet⟩
      rw [pureEq]
      rfl
    · change Stable (d.publicInput u).epoch last (fee + (rest.length+1 + (x.count + volume rest)))
      rwa [show fee + (rest.length+1 + (x.count + volume rest)) =
        fee + 1 + x.count + (rest.length + volume rest) by omega]

public theorem stable_served (served : Served d u g part used rs h)
    (ok : Stable (d.publicInput u).epoch g fee)
    (room : fee + (rs.length + volume rs) ≤ 65536) :
    Quiet ⟨d.address,(d.publicInput u).epoch⟩ g
      (rs.map fun r => ((r.source,r.count),r.answer)) :=
  (stable_served_end served ok room).1

/-- Erase part numbers after matching the actual draw events. -/
public theorem replies_of_receipts {t : Trace} (same : rs.map Receipt.event = events t) :
    (rs.map fun r => ((r.source,r.count),r.answer)) = replies t := by
  have left : (rs.map fun r => ((r.source,r.count),r.answer)) =
      replies (rs.map Receipt.event) := by
    clear same
    induction rs with
    | nil => rfl
    | cons r rs ih => exact congrArg (List.cons _) ih
  rw [left,same]
  clear same left
  induction t with
  | nil => rfl
  | cons step t ih =>
    cases step with
    | incoming => exact ih
    | action op response =>
      cases op <;> first | exact ih | exact congrArg (List.cons _) ih

public theorem stable_trace {t : Trace} (served : Served d u g part used rs h)
    (ok : Stable (d.publicInput u).epoch g fee)
    (room : fee + (rs.length + volume rs) ≤ 65536)
    (same : rs.map Receipt.event = events t) (pref : xs <+: replies t) :
    Quiet ⟨d.address,(d.publicInput u).epoch⟩ g xs := by
  rw [← replies_of_receipts same] at pref
  exact quiet_prefix pref (stable_served served ok room)

end TlsAuthentication.Foundations.Generator.Machine
