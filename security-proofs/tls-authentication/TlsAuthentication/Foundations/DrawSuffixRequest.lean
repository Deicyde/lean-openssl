module

public import TlsAuthentication.Foundations.DrawCancel
public import TlsAuthentication.Foundations.DrawCounters
import all TlsAuthentication.Foundations.DrawCounters
import all TlsAuthentication.Foundations.GeneratorMatch
import all tls.Random
import all HostComp
import all Partial

/-!
# An end marker supplied by the generator game

Immediately after a successful first 32-byte request the public child
exists. Requesting zero bytes from it therefore consumes no additional
host randomness or ideal tape. The returned length code appends two ones
and two zeroes, independent of the real nonce and all service inputs.
-/

namespace TlsAuthentication.Foundations.Generator.Suffix
open Targets Composition Circuit Spec.TlsConn
open Targets.Recorder Targets.Recorder.Progress

variable {Ω S : Type} {d : Deployment Ω S} {u : Ω}
  {rng next : Rng} {counts : Spec.HostOp → Nat} {bs tape : Bytes}

attribute [local irreducible] Rng.draw Rng.setup secondaryRequest instantiateSecondary query Test

private theorem public_child {address : Vector UInt8 4} {now : Nat} {ans : Spec.Answers}
    (draw : (rng.draw ⟨address,now⟩ .publicDrbg 32).run.runFrom ans
      (fun _ => 0) = (some (bs,next),counts)) : ∃ child, next.pub = some child := by
  have ok : Returns (bytes address now rng false 32) (bs,next) :=
    ⟨ans,_,counts,by simpa only [Rng.draw,show (RandomSource.publicDrbg ==
      RandomSource.privateDrbg) = false by rfl] using draw⟩
  unfold bytes at ok
  obtain ⟨_,_,run⟩ := Progress.bind ok
  dsimp only at run
  rw [show 32 / 2^16 = 0 by rfl,show 32 % 2^16 = 32 by rfl,ite_eq_right (by decide : 32 ≠ 0),
    List.replicate_zero,List.nil_append,List.foldlM_cons] at run
  obtain ⟨⟨_,_⟩,req,last⟩ := Progress.bind run
  rw [List.foldlM_nil] at last
  cases pure_ret last
  obtain ⟨⟨_,_⟩,one,two⟩ := Progress.bind req
  cases pure_ret two
  obtain ⟨_,f,_,eq,_⟩ := secondary one
  exact ⟨f,eq⟩

@[expose] public def finish : Oracle.Move := ⟨0,1,[],[]⟩

@[expose] public def marker : Bits := [true,true,false,false]

public theorem empty_reply (within : 1 ≤ d.limits.rounds)
    (draw : (rng.draw ⟨d.address,(d.publicInput u).epoch⟩ .publicDrbg 32).run.runFrom
      (d.host u 1) (fun _ => 0) = (some (bs,next),counts))
    (fits : counts .randomByte ≤ d.limits.bytesPerPart) (ideal : Bool) (xs : Bytes) :
    (query d u ideal ⟨next,1,counts .randomByte,xs,false⟩ finish).2 = marker := by
  obtain ⟨child,eq⟩ := public_child draw
  have zero : (next.draw ⟨d.address,(d.publicInput u).epoch⟩ .publicDrbg 0).run.runFrom
      (d.host u 1) (fun op => if op = .randomByte then counts .randomByte else 0) =
      (some ([],next),fun op => if op = .randomByte then counts .randomByte else 0) := by
    unfold Rng.draw bytes
    rw [show instantiateSecondary d.address (d.publicInput u).epoch next
        (RandomSource.publicDrbg == RandomSource.privateDrbg) = pure next by
      simp [instantiateSecondary,Rng.secondary,eq]]
    rfl
  cases ideal <;> simp [query,finish,Nat.not_lt.mpr within,zero,Nat.not_lt.mpr fits] <;> rfl


@[expose] public def player (c : Oracle.Instruction) : Oracle.Player :=
  ⟨[Oracle.CopyMove.instruction 1 (Probe.request 1),Oracle.CopyMove.instruction 1 finish],c⟩

@[expose] public def frame (aux : Bits) (bs : Bytes) : Bits :=
  (aux ++ true :: octets bs) ++ marker

@[expose] public def Reads (c : Oracle.Instruction) (aux : Bits) (bs : Bytes) :=
  Oracle.guess (Oracle.eval c (frame aux bs))

variable {plan : ServicePlan S} {en : Enrollment Ω} {q : Resources}

private theorem run (d : Deployment Ω S) (plan : ServicePlan S) (en : Enrollment Ω)
    (u : Ω) (c : Oracle.Instruction) (replace : Bool) (tape : Bytes)
    {rng : Rng} (setup : (Rng.setup ⟨d.address,(d.publicInput u).epoch⟩
      (d.publicInput u).cfg).run.run (d.host u 0) = .done rng) :
    Test d plan en u (player c) replace tape ↔
      let first := query d u replace {rng,ideal := tape} (Probe.request 1)
      Oracle.guess (Oracle.eval c ((Probe.aux d plan en u ++ first.2) ++
        (query d u replace first.1 finish).2)) := by
  simp only [Test,setup,player,Oracle.run,List.foldl_cons,List.foldl_nil,
    Oracle.CopyMove.eval 1 (Probe.request 1) (by decide : 0 < 8) (by decide : 1 < 2^1),
    Oracle.CopyMove.eval 1 finish (by decide : 0 < 8) (by decide : 1 < 2^1)]
  rfl

@[expose] public def Ready (d : Deployment Ω S) (u : Ω) (bs : Bytes) :=
  ∃ (g h : Rng) (n : Spec.HostOp → Nat),
    (Rng.setup ⟨d.address,(d.publicInput u).epoch⟩ (d.publicInput u).cfg).run.run
      (d.host u 0) = .done g ∧
    (g.draw ⟨d.address,(d.publicInput u).epoch⟩ .publicDrbg 32).run.runFrom
      (d.host u 1) (fun _ => 0) = (some (bs,h),n) ∧ n .randomByte ≤ d.limits.bytesPerPart

public theorem decision (within : 1 ≤ d.limits.rounds) (ok : Ready d u bs)
    (long : 32 ≤ tape.length) (plan : ServicePlan S) (en : Enrollment Ω) (c : Oracle.Instruction)
    (replace : Bool) :
    Test d plan en u (player c) replace tape ↔ Reads c (Probe.aux d plan en u)
      (if replace then tape.take 32 else bs) := by
  obtain ⟨g,h,n,setup,draw,fits⟩ := ok
  rw [run _ _ _ _ _ _ _ setup]
  dsimp only [Probe.request]
  rw [first_query (by decide) within draw fits long replace]
  dsimp only
  rw [empty_reply within draw fits]
  rfl

public theorem common (within : 1 ≤ d.limits.rounds)
    (plan : ServicePlan S) (en : Enrollment Ω) (c : Oracle.Instruction)
    (fail : ¬ ∃ bs, Ready d u bs) (tape : Bytes) :
    Test d plan en u (player c) false tape ↔ Test d plan en u (player c) true tape := by
  cases setup : (Rng.setup ⟨d.address,(d.publicInput u).epoch⟩
      (d.publicInput u).cfg).run.run (d.host u 0) with
  | loops => simp only [Test,setup]
  | done g =>
    rw [run _ _ _ _ _ _ _ setup,run _ _ _ _ _ _ _ setup]
    have stop : ∀ side, query d u side {rng := g,ideal := tape} (Probe.request 1) =
        ({rng := g,ideal := tape,stopped := true},[false]) := by
      intro side
      cases hx : (g.draw ⟨d.address,(d.publicInput u).epoch⟩ .publicDrbg 32).run.runFrom
          (d.host u 1) (fun _ => 0) with
      | mk out counts =>
        cases out with
        | none => simp [query,Probe.request,Nat.not_lt.mpr within,hx]
        | some pair =>
          obtain ⟨random,next⟩ := pair
          have too : d.limits.bytesPerPart < counts .randomByte :=
            Nat.lt_of_not_ge fun fits => fail ⟨random,g,next,counts,setup,hx,fits⟩
          simp [query,Probe.request,Nat.not_lt.mpr within,hx,too]
    simp only [stop]
    simp [query]

public theorem eligible (env : Conditional.Environment d plan en q) {c : Oracle.Instruction}
    (small : 1298 + c.size ≤ q.work) : Oracle.Eligible q.generator (player c) := by
  have first := Oracle.CopyMove.size_le 1 (Probe.request 1)
  have last := Oracle.CopyMove.size_le 1 finish
  change (Oracle.CopyMove.instruction 1 (Probe.request 1)).size ≤ 5*1+31*(32+0)+148 at first
  change (Oracle.CopyMove.instruction 1 finish).size ≤ 5*1+31*(0+0)+148 at last
  refine ⟨Nat.le_trans (by decide : 2 ≤ 4096) env.cost.draws,?_⟩
  change (Oracle.CopyMove.instruction 1 (Probe.request 1)).size +
    ((Oracle.CopyMove.instruction 1 finish).size + 0) + c.size ≤ q.work
  omega

end TlsAuthentication.Foundations.Generator.Suffix
