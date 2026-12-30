module

public import TlsAuthentication.Foundations.GenFullDestination
public import TlsAuthentication.Foundations.GenFullSizes
public import TlsAuthentication.Foundations.GenFullInit
public import TlsAuthentication.Foundations.GenFullStep
public import TlsAuthentication.Foundations.GenMeterServed
import all TlsAuthentication.Foundations.SeenHost
import all TlsAuthentication.Foundations.OfferReplay
import all TlsAuthentication.Targets.Client
import all TlsAuthentication.Targets.Game
import all TlsAuthentication.Targets.Environment
import all Spec
import all tls.Random
import all tls.Connection.State
import all tls.Connection
import all HostComp
import all Partial

/-! # Replay the captured prefix using one retargeted host row -/

namespace TlsAuthentication.Foundations.Generator.Machine
open Targets Composition Experiment Circuit Spec.TlsConn Spec.TlsClient Recorder.Progress
open ServiceMass (Required)

variable {Ω S : Type} {d : Deployment Ω S} {plan : ServicePlan S} {en : Enrollment Ω}
  {q : Resources} {u v : Ω} {a : d.Attacker} {g : Rng} {xs ys : List Reply}
  {view : Observation} {last : Spec.TlsConn.State} {t : Trace} {b : Wire} {w : Flight}

attribute [local irreducible] Rng.setup Rng.draw Test Oracle.eval query

@[expose] public def Moved (d : Deployment Ω S) (en : Enrollment Ω) (a : d.Attacker)
    (u v : Ω) (g : Rng) (xs : List Reply) :=
  let i := firstIndex d en a (en.seed u) (d.initial u) (setupRow d u)
  let k := if firstUse ⟨d.address,(d.publicInput u).epoch⟩ g (offerRow 1 xs) = 0 then 2 else 1
  0 < i → i ≤ d.limits.rounds → ∀ j, j < d.limits.bytesPerPart →
    d.host u i .randomByte j = d.host v k .randomByte j

private theorem subset_receipts {rs : List Receipt} (same : rs.map Receipt.event = events t)
    (pref : xs ++ ys <+: replies t) :
    ∃ front rest, rs = front ++ rest ∧
      (front.map fun r => ((r.source,r.count),r.answer)) = xs ++ ys := by
  obtain ⟨tail,eq⟩ := pref
  refine ⟨rs.take (xs ++ ys).length,rs.drop (xs ++ ys).length,
    (List.take_append_drop _ _).symm,?_⟩
  rw [List.map_take,replies_of_receipts same,← eq,List.take_left]

public theorem copy_pair (env : Conditional.Environment d plan en q)
    (hu : d.law.support u) (start : Started d u g)
    (done : Composition.execute (spec d.address) (d.game.sample a u).input = .done view)
    (cap : Captured (Recorder.instrument Recorder.actual) d.address
      (d.game.sample a u) view last t b w)
    (demand : xs.map Prod.fst = requests (d.publicInput u).cfg)
    (extra : ys.map Prod.fst = retrySchedule (d.publicInput u).cfg)
    (pref : xs ++ ys <+: replies t)
    (epoch : (d.publicInput u).epoch = (d.publicInput v).epoch)
    (moved : Moved d en a u v g xs) :
    ∃ h, Served d v g 0 0 (offerRow 1 xs ++ offerRow 2 ys) h := by
  obtain ⟨_,rs,setup,same,_,serve,index⟩ := indexed_capture env hu done cap
  obtain rfl := Spec.Partial.done.inj (start.symm.trans setup)
  obtain ⟨front,rest,rfl,matchRows⟩ := subset_receipts same pref
  obtain ⟨h,head⟩ := Generator.served_take serve
  have reqs : (front.map fun r => (r.source,r.count)) =
      requests (d.publicInput u).cfg ++ retrySchedule (d.publicInput u).cfg := by
    have eq := congrArg (List.map Prod.fst) matchRows
    rw [List.map_append,demand,extra,List.map_map] at eq
    exact eq
  have length := full_length cap
  change (requests (d.publicInput u).cfg ++ retrySchedule (d.publicInput u).cfg).length ≤ 2048
    at length
  rw [← reqs,List.length_map] at length
  refine ⟨h,copy_served (post := fun g l => AfterRead (d.publicInput u).epoch l g)
    (copy_step ⟨d.address,(d.publicInput u).epoch⟩) (populated_setup start) head epoch length ?_ ?_
    (Nat.le_trans (by decide) env.cost.depth) ?_⟩
  · intro x mem
    apply full_width (d.publicInput u).cfg (x.source,x.count)
    rw [← reqs]
    exact List.mem_map.mpr ⟨x,mem,rfl⟩
  · rw [← matchRows,List.map_map]
    rfl
  dsimp only
  intro pos limit
  rw [firstUse_prefix pos rest] at index
  unfold Moved at moved
  dsimp only at moved
  rw [← index] at moved
  exact moved pos limit

end TlsAuthentication.Foundations.Generator.Machine
