module

public import TlsAuthentication.Foundations.DrawWindowGame
import all TlsAuthentication.Foundations.DrawBound
import all TlsAuthentication.Foundations.GeneratorMatch
import all TlsAuthentication.Foundations.SessionUnion
import all tls.Random
import all HostComp
import all Partial

/-!
# Cancel failed generator replies before charging a transcript test

Setup and draw failures have identical observations on the two sides.
The resulting bound holds for an arbitrary eligible readout, including
one that returns true on a failed draw. The accepted reference call can
still be at any host position.
-/

namespace TlsAuthentication.Foundations.Generator.Cancellation
open Targets Circuit Composition Experiment Spec.TlsConn Origins
open Origins.TranscriptReplay (joint outcome product)

attribute [local irreducible] Test Rng.setup Rng.draw query

variable {Ω S : Type} {d : Deployment Ω S} {plan : ServicePlan S} {en : Enrollment Ω}
  {q : Resources} {ε : Rat}

@[expose] public def Valid (d : Deployment Ω S) (x : Trial Ω) : Prop :=
  ∃ rng, (Rng.setup ⟨d.address,(d.publicInput x.1).epoch⟩
    (d.publicInput x.1).cfg).run.run (d.host x.1 0) = .done rng ∧
    (query d x.1 true {rng,ideal := tape x} (Probe.request 1)).2 =
      true :: octets ((tape x).take 32)

private theorem same_failure (d : Deployment Ω S) (u : Ω) (rng : Rng) (bs : Bytes)
    (fail : (query d u true {rng,ideal := bs} (Probe.request 1)).2 = [false]) :
    (query d u false {rng,ideal := bs} (Probe.request 1)).2 = [false] := by
  by_cases within : 1 ≤ d.limits.rounds
  · cases hx : (rng.draw ⟨d.address, (d.publicInput u).epoch⟩ .publicDrbg 32).run.runFrom
        (d.host u 1) (fun _ => 0) with
    | mk out counts =>
      cases out with
      | none => simp [query,Probe.request,Nat.not_lt.mpr within,hx]
      | some pair =>
        rcases pair with ⟨random,next⟩
        by_cases fits : counts .randomByte ≤ d.limits.bytesPerPart
        · by_cases long : 32 ≤ bs.length
          · unfold Probe.request at fail
            rw [first_reply (by decide : 0 < 1) within hx fits long true] at fail
            cases fail
          · simp [query,Probe.request,Nat.not_lt.mpr within,hx,Nat.lt_of_not_ge long]
        · simp [query,Probe.request,Nat.not_lt.mpr within,hx,Nat.lt_of_not_ge fits]
  · simp [query,Probe.request,Nat.lt_of_not_ge within]

public theorem common (d : Deployment Ω S) (plan : ServicePlan S) (en : Enrollment Ω)
    (c : Oracle.Instruction) (x : Trial Ω) (fail : ¬ Valid d x) :
    outcome d plan en (detector c) false x ↔ outcome d plan en (detector c) true x := by
  unfold outcome
  cases setup : (Rng.setup ⟨d.address,(d.publicInput x.1).epoch⟩
      (d.publicInput x.1).cfg).run.run (d.host x.1 0) with
  | loops => simp only [Test,setup]
  | done rng =>
    have no := (Match.ideal_reply d x.1 rng (tape x) 1).resolve_right
      (fun ok => fail ⟨rng,setup,ok⟩)
    rw [Generator.decision _ _ _ _ _ _ _ setup,Generator.decision _ _ _ _ _ _ _ setup,
      no,same_failure _ _ _ _ no]

public theorem gap (env : Conditional.Environment d plan en q)
    (gen : GeneratorSecurity d plan en q.generator ε)
    (c : Oracle.Instruction) (fit : Oracle.Eligible q.generator (detector c)) :
    let law := joint d q
    let says := outcome d plan en (detector c)
    law.probability (fun x => Valid d x ∧ says false x) ≤
      law.probability (fun x => Valid d x ∧ says true x) + ε := by
  let law := joint d q
  let says := outcome d plan en (detector c)
  have changeGame : law.probability (says false) ≤ law.probability (says true) + ε :=
    (gen _ _ _ (product env) _ fit).1
  have misses : law.probability (fun x => ¬ Valid d x ∧ says false x) =
      law.probability (fun x => ¬ Valid d x ∧ says true x) := by
    exact law.probability_congr fun x _ =>
      ⟨fun h => ⟨h.1,(common d plan en c x h.1).mp h.2⟩,
       fun h => ⟨h.1,(common d plan en c x h.1).mpr h.2⟩⟩
  rw [law.probability_split (says false) (Valid d),law.probability_split (says true) (Valid d),
    misses,Rat.add_assoc _ _ ε,Rat.add_comm _ ε,← Rat.add_assoc] at changeGame
  exact Rat.add_le_add_right.mp changeGame

public theorem captured (env : Conditional.Environment d plan en q)
    (gen : GeneratorSecurity d plan en q.generator ε) (a : d.Attacker)
    (c : Oracle.Instruction) (fit : Oracle.Eligible q.generator (detector c)) :
    d.law.probability (CapturedNonce d plan en a (reads c)) ≤
      (joint d q).probability (fun x => reads c (Probe.aux d plan en x.1) x.2.1) + ε := by
  refine Rat.le_trans (transport_bound env a (reads c) (k := 1)
    (by decide) (Nat.le_trans (by decide) env.cost.depth)) ?_
  refine Rat.le_trans ?_ (Rat.le_trans (gap env gen c fit) (Rat.add_le_add_right.mpr ?_))
  · rw [← (product env).2.1]
    apply Origins.event_le
    rintro x hx ⟨bs,yes,req⟩
    obtain ⟨rng,setup,replies⟩ := req.replies
    have len : (tape x).length = q.draws := (product env).1.1 x hx
    have space := env.cost.draws
    have long : 32 ≤ (tape x).length := by omega
    refine ⟨⟨rng,setup,replies _ long true⟩,?_⟩
    apply (Generator.decision _ _ _ _ _ _ _ setup).mpr
    have reply : (query d x.1 false {rng,ideal := tape x} (Probe.request 1)).2 =
        true :: octets bs := replies _ long false
    rw [reply]
    exact yes
  · apply Origins.event_le
    rintro ⟨u,bs,rest⟩ hx ⟨⟨rng,setup,reply⟩,hit⟩
    have ok := (Generator.decision _ _ _ _ _ _ _ setup).mp hit
    have len : bs.length = 32 := ((trial_support _ _ _).mp hx).2.1
    rw [reply] at ok
    change reads c (Probe.aux d plan en u) ((bs ++ rest).take 32) at ok
    rwa [List.take_left' len] at ok

end TlsAuthentication.Foundations.Generator.Cancellation
