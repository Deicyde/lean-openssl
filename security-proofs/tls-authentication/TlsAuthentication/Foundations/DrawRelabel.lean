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

/-! # Moving the first successful public draw to a designated host row

The schedule depends on enrollment, service state and the fixed program.
Its first connect is independent of the host grid. Only the setup row
and the bounded bytes used in the first draw have to be preserved.
-/

namespace TlsAuthentication.Foundations.Generator
open Targets Composition Experiment Spec.TlsConn

variable {Ω S : Type} {d : Deployment Ω S} {plan : ServicePlan S}
  {en : Enrollment Ω} {q : Resources} {u v : Ω} {a : d.Attacker}

@[expose] public def indexFor (d : Deployment Ω S) (en : Enrollment Ω) (a : d.Attacker)
    (seed : Bytes) (initial : S) : Nat :=
  let script := d.game.interpret d.limits.work a (en.generate seed).1
  Recorder.firstPart ((Targets.compile d.server script initial []).plan []) 0

public theorem index_eq (reg : Registered d en) (hu : d.law.support u) :
    indexFor d en a (en.seed u) (d.initial u) =
      Recorder.firstPart ((d.game.sample a u).schedule.plan []) 0 := by
  unfold indexFor
  rw [reg.sampled u hu]
  rfl

public theorem public_index (env : Conditional.Environment d plan en q)
    {xs ys : Circuit.Bits} (hu : d.law.support u) (hv : d.law.support v)
    (same : ReplayInput.Same (Probe.aux d plan en u ++ xs) (Probe.aux d plan en v ++ ys)) :
    indexFor d en a (en.seed u) (d.initial u) = indexFor d en a (en.seed v) (d.initial v) ∧
      (∀ view, d.game.log a u view = d.game.log a v view) ∧ ReplayInput.Same xs ys := by
  simp only [Probe.aux,List.append_assoc] at same
  obtain ⟨profile,credentials,more⟩ := env.registry.replay_prefix hu hv same
  obtain ⟨tapes,tail⟩ := ReplayInput.octetList more
  obtain ⟨schedule,entries⟩ := ReplayServer.replay env.server env.coins hu hv profile credentials tapes a
  rw [index_eq env.registry hu,index_eq env.registry hv,schedule]
  exact ⟨rfl,entries,tail⟩

attribute [local irreducible] Spec.TlsConn.Rng.draw

public theorem transported_request (env : Conditional.Environment d plan en q)
    {view : Observation} {last : Spec.TlsConn.State} {t : Trace} {b : Wire} {w : Flight}
    {k : Nat} (positive : 0 < k) (limit : k ≤ d.limits.rounds)
    (hu : d.law.support u) (hv : d.law.support v) (seed : en.seed u = en.seed v)
    (initRow : ∀ j, j < d.limits.bytesPerPart →
      d.host u 0 .randomByte j = d.host v 0 .randomByte j)
    (firstRow : ∀ i, 0 < i → i ≤ d.limits.rounds → i = indexFor d en a (en.seed u) (d.initial u) →
      ∀ j, j < d.limits.bytesPerPart → d.host u i .randomByte j = d.host v k .randomByte j)
    (done : Composition.execute (spec d.address) (d.game.sample a u).input = .done view)
    (cap : Captured (Recorder.instrument Recorder.actual) d.address
      (d.game.sample a u) view last t b w) :
    FirstRequest d v (Origins.firstRandom b) k := by
  have profile : d.publicInput u = d.publicInput v := by
    have eq := congrArg (fun x => (en.generate x).1) seed
    rwa [env.registry.sampled u hu,env.registry.sampled v hv] at eq
  let i := Recorder.firstPart ((d.game.sample a u).schedule.plan []) 0
  obtain ⟨s,init,x,y,r,tail,pos,within,same,possible,alive,live,run,spent,head⟩ :=
    Recorder.captured_part (x := d.game.sample a u) (env.capacity a u hu) done cap
  obtain ⟨next,counts,draw,fits⟩ :=
    Recorder.first_draw_count possible alive live run head
  have left (i : Nat) : d.host u i .clock 0 / 10^9 = (d.publicInput u).epoch := env.clock u hu i 0
  have right : d.host v 0 .clock 0 / 10^9 = (d.publicInput v).epoch := env.clock v hv 0 0
  have time : d.host u 0 .clock 0 / 10^9 = d.host v 0 .clock 0 / 10^9 := by
    rw [left,right,profile]
  obtain ⟨copy,_⟩ := ReplayHost.start_congr (b := d.host v) (plan := (d.game.sample a u).schedule.plan [])
    (cfg := (d.publicInput u).cfg) (env.capacity a u hu) init initRow time
  have setup := setup_rng copy
  rw [right,profile] at setup
  change (x.rng.draw ⟨d.address,d.host u i .clock 0 / 10^9⟩ .publicDrbg 32).run.runFrom
    (d.host u i) (fun _ => 0) = (some (Origins.firstRandom b,next),counts) at draw
  rw [left,profile,same] at draw
  have bound : counts .randomByte ≤ d.limits.bytesPerPart := Nat.le_trans fits spent
  refine ⟨Origins.firstRandom_length cap,positive,limit,s.rng,next,counts,setup,?_,bound⟩
  apply ReplayHost.random_congr draw
  · have one := ReplayHost.only_clock
      (Recorder.draw_bytes ⟨d.address,(d.publicInput v).epoch⟩ s.rng .publicDrbg 32)
      (d.host u i) (fun _ => 0)
    rw [draw] at one
    exact one
  · exact fun j hj => firstRow i pos within (index_eq env.registry hu).symm j
      (Nat.lt_of_lt_of_le hj bound)

end TlsAuthentication.Foundations.Generator
