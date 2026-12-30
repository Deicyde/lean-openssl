module

public import TlsAuthentication.Foundations.GenExecSizeDraw
public import TlsAuthentication.Foundations.OfferTable
import all TlsAuthentication.Foundations.GeneratorProbe
import all TlsAuthentication.Foundations.OfferTable

/-!
# Widths of the real and ideal generator offer observations

Use the exact lengths of the replayed draws and the existing bound on
the first offer's schedule. Truncated ideal replies and early failure
are already included in the ideal response estimate.
-/

namespace TlsAuthentication.Foundations.Generator.Machine
open Targets Circuit Composition Experiment Recorder.Progress Spec.TlsConn

variable {Ω S : Type} {d : Deployment Ω S} {plan : ServicePlan S} {en : Enrollment Ω}
  {q : Resources} {u : Ω} {xs : List Reply} {r : Recorder}
  {addr : Vector UInt8 4} {sample : Sample} {view : Observation}
  {last : Spec.TlsConn.State} {t : Trace} {b : Wire} {w : Flight}

private theorem encoded (sized : ∀ x ∈ xs, x.2.length = x.1.2) :
    (responses false [] (offerRow 1 xs)).length ≤
      10 * volume ((xs.map Prod.fst).map ticket) + 4 * xs.length := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    have bound := ih (fun y hy => sized y (List.mem_cons_of_mem _ hy))
    have head := Probe.header_bound x.2.length
    have exactLen := sized x List.mem_cons_self
    simp only [offerRow,volume,List.map_cons,List.sum_cons,ticket,List.length_cons,
      responses,List.length_append,answer,Bool.false_eq_true,↓reduceIte,List.drop_nil,
      octets,vectorBits,Probe.raw_length] at bound ⊢
    omega

public theorem sent_limit (env : Conditional.Environment d plan en q)
    (hu : d.law.support u)
    (cap : Captured r addr sample view last t b w)
    (pref : xs.map event <+: t)
    (demand : xs.map Prod.fst = requests (d.publicInput u).cfg) :
    (sent d plan en u xs).length ≤ 10*q.endpoint + 140000 := by
  obtain ⟨_,_,⟨_,_,logged⟩,_⟩ := cap
  have exactLen := logged_length logged
  obtain ⟨rest,eq⟩ := pref
  rw [←eq,replies_append,replies_event] at exactLen
  have size := encoded (xs := xs) (fun x hx => exactLen x (List.mem_append_left _ hx))
  obtain ⟨count,total⟩ := schedule_size (env.framing u hu)
  rw [schedule,←demand,List.length_map,List.length_map] at count
  rw [schedule,←demand] at total
  have aux := Probe.width_bound env.cost hu
  rw [sent,List.length_append]
  omega

private theorem square (cost : Adequate d plan en q) :
    10*q.endpoint + 140000 ≤ q.endpoint*q.endpoint := by
  have low : 2^24 ≤ q.endpoint := by
    have := cost.traffic
    have := cost.size.network
    omega
  have room := Nat.mul_le_mul_right q.endpoint (show 11 ≤ q.endpoint by omega)
  omega

public theorem sent_length (env : Conditional.Environment d plan en q)
    (hu : d.law.support u)
    (cap : Captured r addr sample view last t b w)
    (pref : xs.map event <+: t)
    (demand : xs.map Prod.fst = requests (d.publicInput u).cfg) :
    (sent d plan en u xs).length ≤ q.endpoint*q.endpoint :=
  Nat.le_trans (sent_limit env hu cap pref demand) (square env.cost)

public theorem supplied_length (env : Conditional.Environment d plan en q)
    (hu : d.law.support u) (n : Nat) (bs : Bytes) :
    (supplied d plan en u n bs).length ≤ q.endpoint*q.endpoint :=
  Nat.le_trans (Offer.ideal_limit env hu n bs) (square env.cost)

end TlsAuthentication.Foundations.Generator.Machine
