module

public import TlsAuthentication.Foundations.DrawSourceTrace
import all TlsAuthentication.Foundations.DrawReplay
import all TlsAuthentication.Foundations.FullRecording
import all TlsAuthentication.Foundations.CaptureFlight
import all TlsAuthentication.Targets.Client
import all TlsAuthentication.Targets.Game
import all tls.Connection.State
import all tls.Random

/-! # Request counts on the original meter

The first two public requests and at least one private share cost 33
each. Public certificate requests cost 17 each, but only finitely many
certificate copies are available. Remaining requests cost at least 29.
-/

namespace TlsAuthentication.Targets.Recorder.DrawSource
open Composition Experiment Foundations Spec.TlsConn Progress

private theorem group_min (gs : List Spec.Tlsext.NamedGroup) :
    gs.length ≤ (gs.flatMap shareRequests).length ∧
    32 * (gs.flatMap shareRequests).length ≤ size (gs.flatMap shareRequests) := by
  induction gs with
  | nil => exact ⟨Nat.le_refl _,Nat.le_refl _⟩
  | cons g gs ih =>
    have one : 1 ≤ (shareRequests g).length ∧
        32 * (shareRequests g).length ≤ size (shareRequests g) := by
      unfold shareRequests
      split <;> decide
    rw [List.flatMap_cons,List.length_cons,List.length_append,size_append]
    omega

private theorem hello_min (cfg : Config) {extra : List Request} (ok : Extra extra) :
    3 ≤ (requests cfg ++ extra).length ∧
    32 * (requests cfg ++ extra).length ≤ size (requests cfg ++ extra) := by
  have shares := group_min cfg.keyShareGroups
  have pos := List.length_pos_iff.mpr cfg.keyShareGroups_sublist.1
  have retry : 32 * extra.length ≤ size extra := by
    rcases ok with rfl | rfl | rfl <;> decide
  rw [List.length_append,size_append]
  rw [show size (requests cfg) = 32 + (32 + size (cfg.keyShareGroups.flatMap shareRequests)) by rfl]
  simp only [requests,List.length_cons]
  omega

private theorem private_min {ns : List Nat} (s : Sizes ns) :
    28 * (privateRequests ns).length ≤ size (privateRequests ns) := by
  induction ns with
  | nil => exact Nat.le_refl _
  | cons k ks ih =>
    have head := s k List.mem_cons_self
    simp [widths] at head
    have tail := ih (fun n m => s n (List.mem_cons_of_mem _ m))
    change 28 * ((privateRequests ks).length + 1) ≤ k + size (privateRequests ks)
    omega

private theorem public_size (n : Nat) :
    size (List.replicate n (.publicDrbg,16)) = n * 16 := by
  simp [size,List.sum_replicate_nat]

public theorem charge (t : Trace) : Meter.charges t = (asks t).length + size (asks t) := by
  induction t with
  | nil => rfl
  | cons a t ih =>
    cases a with
    | incoming => change 0 + Meter.charges t = _; rw [Nat.zero_add]; exact ih
    | action op reply =>
      cases op <;> try (change 0 + Meter.charges t = _; rw [Nat.zero_add]; exact ih)
      rename_i src n
      change 1 + n + Meter.charges t = (asks t).length + 1 + (n + size (asks t))
      omega

variable {addr : Vector UInt8 4} {x : Sample} {v : Observation} {r : Recorder}
  {last : State} {t : Trace} {b : Wire} {w : Flight}

/-- Counting the requests alone significantly underestimates the charge,
even when the path builder performs an unusually large number of reads. -/
public theorem minimum (cap : Captured r addr x v last t b w) :
    3 ≤ (asks t).length ∧ 17 * (asks t).length + 48 ≤ Meter.charges t ∧
    29 * (asks t).length + 20 ≤ Meter.charges t +
      12 * x.config.anchors.length + 2 * w.certificate.body.items.length := by
  obtain ⟨extra,n,ns,h,s,price,order⟩ := captured cap
  have front := hello_min x.config h
  have back := private_min s
  rw [charge,order,List.length_append,List.length_append,List.length_replicate,
    size_append,size_append,public_size]
  omega

private theorem events (t : Trace) : asks (Generator.events t) = asks t := by
  induction t with
  | nil => rfl
  | cons a t ih =>
    cases a with
    | incoming => exact ih
    | action op reply =>
      cases op <;> first | exact ih | exact congrArg (List.cons _) ih

private theorem receipt_requests (rs : List Generator.Receipt) :
    asks (rs.map Generator.Receipt.event) = rs.map (fun y => (y.source,y.count)) := by
  induction rs with
  | nil => rfl
  | cons x xs ih => exact congrArg (List.cons _) ih

/-- This applies to every receipt list matching the capture, in particular
the served sequence extracted by `captured_draws`. -/
public theorem receipts {rs : List Generator.Receipt} (cap : Captured r addr x v last t b w)
    (record : rs.map Generator.Receipt.event = Generator.events t) :
    (∀ y ∈ rs, y.count ∈ widths y.source) ∧
    rs.length = (asks t).length ∧ 16 * rs.length + 48 ≤ Generator.volume rs := by
  have eq := receipt_requests rs
  rw [record,events] at eq
  have valid := captured_widths cap
  have min := (minimum cap).2.1
  rw [charge,eq,List.length_map] at min
  rw [eq] at valid
  refine ⟨fun y m => valid _ (List.mem_map.mpr ⟨_,m,rfl⟩),by rw [eq,List.length_map],?_⟩
  simp only [size,List.map_map,Function.comp_def] at min
  change 17 * rs.length + 48 ≤ rs.length + Generator.volume rs at min
  omega

/-- Charge setup as well. For a real completed execution outside the
existing exhaustion event the original draw parameter bounds both
the total number of requests and the more expensive private suffix. -/
public theorem metered {Ω S : Type} {d : Deployment Ω S} {plan : ServicePlan S}
    {en : Enrollment Ω} {q : Resources} {ω : Ω} {a : d.Attacker}
    (env : Conditional.Environment d plan en q)
    (hw : d.law.support ω) (within : ¬ Meter.Overrun d q.draws a ω)
    (done : Composition.execute (spec d.address) (d.game.sample a ω).input = .done v)
    (cap : Captured (instrument actual) d.address (d.game.sample a ω) v last t b w) :
    17 * (asks t).length + 164 ≤ q.draws ∧
    29 * (asks t).length + 128 ≤ q.draws + 12 * ((d.publicInput ω).cfg.anchors.length + 2730) := by
  obtain ⟨_,fee,_,_,_,base,_,bill,room,_⟩ := captured_draws env hw within done cap
  have body := captured_cap (actual_advances _ _) done cap
  obtain ⟨_,one,two⟩ := minimum cap
  change 29 * (asks t).length + 20 ≤ Meter.charges t +
    12 * (d.publicInput ω).cfg.anchors.length + 2 * w.certificate.body.items.length at two
  omega

end TlsAuthentication.Targets.Recorder.DrawSource
