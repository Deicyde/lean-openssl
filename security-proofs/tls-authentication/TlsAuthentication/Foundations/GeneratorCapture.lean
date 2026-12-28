module

public import TlsAuthentication.Foundations.FirstDrawPath
public import TlsAuthentication.Foundations.GeneratorDraw
public import TlsAuthentication.Foundations.GeneratorFirst
public import TlsAuthentication.Contract
import all TlsAuthentication.Foundations.FullRecording
import all TlsAuthentication.Targets.Environment
import all TlsAuthentication.Targets.Game
import all Spec
import all tls.Connection.State
import all tls.Random
import all HostComp
import all Partial

/-!
# The first real generator query, on the adaptive path of a capture

The part and counters come from the reference execution. The evidence
precedes the choice of replacement tape. Finding one charged player that
follows these paths on every supported input is a separate construction.
-/

namespace TlsAuthentication.Foundations.Generator
open Targets Composition Experiment Spec.TlsConn

variable {Ω S : Type} {d : Deployment Ω S} {plan : ServicePlan S}
  {en : Enrollment Ω} {q : Resources} {ω : Ω}

@[expose] public def FirstRequest (d : Deployment Ω S) (ω : Ω) (bs : Bytes) (k : Nat) : Prop :=
  bs.length = 32 ∧ 0 < k ∧ k ≤ d.limits.rounds ∧
  ∃ (rng next : Rng) (counts : Spec.HostOp → Nat),
    (Rng.setup ⟨d.address, (d.publicInput ω).epoch⟩ (d.publicInput ω).cfg).run.run
      (d.host ω 0) = .done rng ∧
    (rng.draw ⟨d.address, (d.publicInput ω).epoch⟩ .publicDrbg 32).run.runFrom
      (d.host ω k) (fun _ => 0) = (some (bs,next),counts) ∧
    counts .randomByte ≤ d.limits.bytesPerPart

public theorem captured_request (env : Conditional.Environment d plan en q)
    {a : d.Attacker} {v : Observation} {last : Spec.TlsConn.State}
    {t : Trace} {b : Wire} {w : Flight}
    (hw : d.law.support ω)
    (done : Composition.execute (spec d.address) (d.game.sample a ω).input = .done v)
    (cap : Captured (Recorder.instrument Recorder.actual) d.address
      (d.game.sample a ω) v last t b w) :
    ∃ k, FirstRequest d ω (Origins.firstRandom b) k := by
  obtain ⟨s,init,k,x,y,reply,tail,pos,within,same,possible,alive,live,run,spent,head⟩ :=
    Recorder.captured_first (x := d.game.sample a ω) (env.capacity a ω hw) done cap
  obtain ⟨next,counts,draw,fits⟩ :=
    Recorder.first_draw_count possible alive live run head
  have setup := setup_rng init
  have clock (j : Nat) : d.host ω j .clock 0 / 10^9 = (d.publicInput ω).epoch :=
    env.clock ω hw j 0
  change (Rng.setup ⟨d.address, d.host ω 0 .clock 0 / 10^9⟩ (d.publicInput ω).cfg).run.run
    (d.host ω 0) = .done s.rng at setup
  change (x.rng.draw ⟨d.address,d.host ω k .clock 0 / 10^9⟩ .publicDrbg 32).run.runFrom
    (d.host ω k) (fun _ => 0) = (some (Origins.firstRandom b,next),counts) at draw
  rw [clock] at setup
  rw [clock,same] at draw
  exact ⟨k,Origins.firstRandom_length cap,pos,within,s.rng,next,counts,setup,draw,
    Nat.le_trans fits spent⟩

public theorem FirstRequest.replies {bs : Bytes} {k : Nat} (h : FirstRequest d ω bs k) :
    ∃ rng, (Rng.setup ⟨d.address,(d.publicInput ω).epoch⟩ (d.publicInput ω).cfg).run.run
      (d.host ω 0) = .done rng ∧
      ∀ tape : Bytes, 32 ≤ tape.length → ∀ replace : Bool,
        (query d ω replace {rng, ideal := tape} ⟨0,k,List.replicate 32 0,[]⟩).2 =
          true :: Circuit.octets (if replace then tape.take 32 else bs) := by
  obtain ⟨_,pos,within,rng,_,_,setup,draw,fits⟩ := h
  exact ⟨rng,setup,fun _ long => first_reply pos within draw fits long⟩

end TlsAuthentication.Foundations.Generator
