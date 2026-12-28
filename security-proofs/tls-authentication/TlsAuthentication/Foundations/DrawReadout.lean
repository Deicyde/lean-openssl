module

public import TlsAuthentication.Foundations.DrawCancel
public import TlsAuthentication.Foundations.HashWire
public import TlsAuthentication.Foundations.CaExactNetwork
public import TlsAuthentication.Foundations.TranscriptExcess
import all TlsAuthentication.Foundations.DrawDictionaryFlight
import all TlsAuthentication.Foundations.SessionUnion

/-!
# One network round as a generator test

An arbitrary round can evaluate its tag on the generator game's public
input and first successful reply. No fixed input width, guess of the
host position, rejection rule or lookup-table bound is needed.
-/

namespace TlsAuthentication.Foundations.Origins.Readout
open Targets Circuit Composition Experiment Spec.TlsConn Generator TranscriptReplay
open Dictionary (Hit nonce)

variable {Ω S : Type} {d : Deployment Ω S} {plan : ServicePlan S} {en : Enrollment Ω}
  {q : Resources} {e : Advantages} {l : Limits}

public structure TestRound (l : Limits) where
  round : Round
  price : round.size ≤ l.work

@[expose] public def fromNetwork (a : d.Attacker) (r : Round) (mem : r ∈ a.val) :
    TestRound d.limits :=
  ⟨r,Nat.le_trans (Authority.Exact.round_le mem) a.property.2⟩

@[expose] public def TestRound.check (t : TestRound l) : Oracle.Instruction :=
  ⟨t.round,TranscriptReplay.empty⟩

@[expose] public def TestRound.bit (t : TestRound l) (aux : Bits) (bs : Bytes) : Prop :=
  readNat (gates (aux ++ true :: octets bs) t.round.code) t.round.tag.toList % 2 = 1

public theorem TestRound.eligible (t : TestRound d.limits) (cost : Adequate d plan en q) :
    Oracle.Eligible q.generator (detector t.check) := by
  have query := Oracle.CopyMove.size_le 1 (Probe.request 1)
  change (Oracle.CopyMove.instruction 1 (Probe.request 1)).size ≤ 5*1+31*(32+0)+148 at query
  have p := t.price
  have room := cost.size.network
  have low := cost.traffic
  have paid := Nat.le_trans (Nat.mul_le_mul_left q.endpoint
    (Nat.succ_le_succ cost.depth)) cost.simulation
  have empty : TranscriptReplay.empty.size = 26 := by decide +kernel
  refine ⟨Nat.le_trans (by decide : 1 ≤ 4096) cost.draws,?_⟩
  change (Oracle.CopyMove.instruction 1 (Probe.request 1)).size + 0 +
    (t.round.size + TranscriptReplay.empty.size) ≤ q.work
  omega

@[expose] public def Real (d : Deployment Ω S) (plan : ServicePlan S) (en : Enrollment Ω)
    (a : d.Attacker) (t : TestRound d.limits) (u : Ω) :=
  CapturedNonce d plan en a t.bit u

@[expose] public def Ideal (d : Deployment Ω S) (plan : ServicePlan S) (en : Enrollment Ω)
    (t : TestRound d.limits) (x : Trial Ω) :=
  t.bit (Probe.aux d plan en x.1) x.2.1

public theorem transfer (env : Conditional.Environment d plan en q)
    (gen : GeneratorSecurity d plan en q.generator e.generator)
    (a : d.Attacker) (t : TestRound d.limits) :
    d.law.probability (Real d plan en a t) ≤
      (joint d q).probability (Ideal d plan en t) + e.generator :=
  Cancellation.captured env gen a t.check (t.eligible env.cost)

public theorem real_iff (env : Conditional.Environment d plan en q)
    (a : d.Attacker) (t : TestRound d.limits) {u : Ω} (hu : d.law.support u)
    (hit : Hit d q a SignedOmission u) :
    Real d plan en a t u ↔ t.bit (Probe.aux d plan en u) (nonce d a u) := by
  constructor
  · rintro ⟨v,last,s,b,w,done,cap,yes⟩
    rw [Dictionary.chosen env hu (a := a) (bs := firstRandom b)
      ⟨v,last,s,b,w,done,cap,rfl⟩]
    exact yes
  · intro yes
    obtain ⟨⟨v,last,s,b,w,done,cap,eq⟩,_⟩ := Dictionary.represented env hu hit
    exact ⟨v,last,s,b,w,done,cap,by rw [eq]; exact yes⟩

/-- Each program is fixed independently of its 32-byte challenge. -/
@[expose] public def RepresentsAt (pick : Ω × Bytes → HashWire.Trial l) (x : Trial Ω) :=
  let t := pick (x.1,x.2.2)
  Represents x.2.1 ⟨t.first.payload x.2.1,t.client.payload x.2.1,t.server.payload x.2.1⟩

public theorem price (env : Conditional.Environment d plan en q)
    (hash : TranscriptHashSecurity (q.limits 1) e.hash)
    (pick : Ω × Bytes → HashWire.Trial d.limits) :
    (joint d q).probability (RepresentsAt pick) ≤ e.hash := by
  refine nonce_bound d.law (q.draws - 32) hash _ fun z =>
    ⟨(pick z).player,(pick z).eligible env.cost,?_⟩
  rintro x _ rfl yes
  exact (pick _).win yes

end TlsAuthentication.Foundations.Origins.Readout
