module

public import TlsAuthentication.Foundations.DrawPart
public import TlsAuthentication.Foundations.FirstNonceBound
public import TlsAuthentication.Foundations.IndepCoins
import all TlsAuthentication.Foundations.FullRecording
import all TlsAuthentication.Foundations.SeenHost
import all TlsAuthentication.Foundations.AnnotateClock
import all TlsAuthentication.Targets.Environment
import all TlsAuthentication.Targets.Client
import all Spec
import all tls.Random
import all tls.Connection
import all tls.Connection.State
import all HostComp
import all Partial

public import TlsAuthentication.Foundations.OfferPart
public import TlsAuthentication.Foundations.DrawScript
public import TlsAuthentication.Foundations.DrawRelabel
import all TlsAuthentication.Foundations.GeneratorDraw
import all TlsAuthentication.Foundations.DrawRelabel
import all TlsAuthentication.Foundations.CaptureBinding
import all TlsAuthentication.Handshake
import all tls.Messages.ClientHello

/-! # Replay the complete initial offer on one designated oracle row -/

namespace TlsAuthentication.Foundations.Generator
open Targets Composition Experiment Spec.TlsConn

variable {Ω S : Type} {d : Deployment Ω S} {plan : ServicePlan S}
  {en : Enrollment Ω} {q : Resources} {u v : Ω} {a : d.Attacker}


open Recorder.Progress

@[expose] public def offerRow (k : Nat) (xs : List Reply) : List Receipt :=
  xs.map fun x => ⟨k,x.1.1,x.1.2,x.2⟩

private theorem receipt_row (k : Nat) (xs : List Reply) :
    receipts k (xs.map event) = offerRow k xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact congrArg (List.cons _) ih

private theorem served_take {g last : Rng} {part used : Nat} {rs tail : List Receipt}
    (run : Served d u g part used (rs ++ tail) last) :
    ∃ mid, Served d u g part used rs mid := by
  induction rs generalizing g part used with
  | nil => exact ⟨g,.nil⟩
  | cons x xs ih =>
    cases run with
    | ask pos order limit draw fits more =>
      obtain ⟨mid,front⟩ := ih more
      exact ⟨mid,.ask pos order limit draw fits front⟩

@[expose] public def Offered (d : Deployment Ω S) (ω : Ω) (xs : List Reply) (k : Nat) : Prop :=
  ∃ g last, (Rng.setup ⟨d.address,(d.publicInput ω).epoch⟩
    (d.publicInput ω).cfg).run.run (d.host ω 0) = .done g ∧
    Served d ω g 0 0 (offerRow k xs) last

public theorem offer_prefix {x : Sample} {view : Observation} {last : Spec.TlsConn.State} {t : Trace}
    {b : Wire} {w : Flight} {addr : Vector UInt8 4}
    (cap : Captured (Recorder.instrument Recorder.actual) addr x view last t b w) :
    ∃ xs : List Reply, xs.map event <+: t ∧ xs.map Prod.fst = requests x.config := by
  have body := cap.2.2.2.2.2.2.1
  obtain ⟨_, _, _, _, _, _, _, _, _, _, ⟨_, _, _, ⟨_, _, built, _⟩, _⟩, _⟩ := body
  obtain ⟨xs,eq,demand⟩ := first_requests built
  exact ⟨xs,⟨_,eq.symm⟩,demand⟩

attribute [local irreducible] Spec.TlsConn.Rng.draw

public theorem transported_offer (env : Conditional.Environment d plan en q)
    {view : Observation} {last : Spec.TlsConn.State} {t : Trace} {b : Wire} {w : Flight}
    {k : Nat} (positive : 0 < k) (limit : k ≤ d.limits.rounds)
    (hu : d.law.support u) (hv : d.law.support v) (seed : en.seed u = en.seed v)
    (initRow : ∀ j, j < d.limits.bytesPerPart →
      d.host u 0 .randomByte j = d.host v 0 .randomByte j)
    (firstRow : ∀ i, 0 < i → i ≤ d.limits.rounds → i = indexFor d en a (en.seed u) (d.initial u) →
      ∀ j, j < d.limits.bytesPerPart → d.host u i .randomByte j = d.host v k .randomByte j)
    {xs : List Reply} (pref : xs.map event <+: t)
    (demand : xs.map Prod.fst = requests (d.publicInput u).cfg)
    (done : Composition.execute (spec d.address) (d.game.sample a u).input = .done view)
    (cap : Captured (Recorder.instrument Recorder.actual) d.address
      (d.game.sample a u) view last t b w) :
    Offered d v xs k := by
  have profile : d.publicInput u = d.publicInput v := by
    have eq := congrArg (fun x => (en.generate x).1) seed
    rwa [env.registry.sampled u hu,env.registry.sampled v hv] at eq
  let i := Recorder.firstPart ((d.game.sample a u).schedule.plan []) 0
  have posXs : xs ≠ [] := by
    rintro rfl
    cases demand
  obtain ⟨s,init,x,y,r,pos,within,same,possible,alive,live,run,spent,front⟩ :=
    Recorder.captured_offer (x := d.game.sample a u) posXs pref (env.capacity a u hu) done cap
  have left (i : Nat) : d.host u i .clock 0 / 10^9 = (d.publicInput u).epoch := env.clock u hu i 0
  have right : d.host v 0 .clock 0 / 10^9 = (d.publicInput v).epoch := env.clock v hv 0 0
  have time : d.host u 0 .clock 0 / 10^9 = d.host v 0 .clock 0 / 10^9 := by
    rw [left,right,profile]
  obtain ⟨copy,_⟩ := ReplayHost.start_congr (b := d.host v) (plan := (d.game.sample a u).schedule.plan [])
    (cfg := (d.publicInput u).cfg) (env.capacity a u hu) init initRow time
  have setup := setup_rng copy
  rw [right,profile] at setup
  let chunk := Recorder.actual d.address x (d.host u i)
  have counted := Recorder.causal_replay_count possible alive live run
  change (Recorder.replayDraws ⟨d.address,d.host u i .clock 0 / 10^9⟩ x.rng chunk).runFrom
    (d.host u i) Recorder.beginCounts = (some y.rng,Recorder.spent d.address x (d.host u i)) at counted
  rw [left,profile,same] at counted
  have copyDraw := ReplayHost.random_congr (b := d.host v k) counted (ReplayHost.replay_clock counted)
    (fun j hj => firstRow i pos within (index_eq env.registry hu).symm j (Nat.lt_of_lt_of_le hj spent))
  have whole := replay_part (d := d) (ω := v) (part := 0) (used := 0) (xs := [])
    positive (Nat.zero_le _) limit (by rw [ite_eq_right (Nat.ne_of_gt positive)];rfl)
    copyDraw spent (fun _ _ _ => .nil)
  obtain ⟨tail,eq⟩ := front
  change xs.map event ++ tail = chunk at eq
  rw [List.append_nil,← eq,receipts,List.filterMap_append] at whole
  obtain ⟨mid,sub⟩ := served_take (rs := receipts k (xs.map event)) whole
  rw [receipt_row] at sub
  exact ⟨_,_,setup,sub⟩

end TlsAuthentication.Foundations.Generator
