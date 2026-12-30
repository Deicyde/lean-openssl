module

public import TlsAuthentication.Foundations.DrawSuffixCost
public import TlsAuthentication.Foundations.DrawCancel
import all TlsAuthentication.Foundations.SessionUnion
import all tls.Random
import all HostComp
import all Partial

/-! # Transfer any charged Boolean test of the actual ClientHello nonce -/

namespace TlsAuthentication.Foundations.Generator.Suffix
open Targets Circuit Composition Experiment Spec.TlsConn Origins
open Origins.TranscriptReplay (joint outcome product)

attribute [local irreducible] Test Rng.setup Rng.draw query

variable {Ω S : Type} {d : Deployment Ω S} {plan : ServicePlan S} {en : Enrollment Ω}
  {q : Resources} {ε : Rat}

@[expose] public def Valid (d : Deployment Ω S) (x : Trial Ω) : Prop :=
  ∃ bs, Ready d x.1 bs

public theorem gap (env : Conditional.Environment d plan en q)
    (gen : GeneratorSecurity d plan en q.generator ε)
    (c : Oracle.Instruction) (fit : Oracle.Eligible q.generator (player c)) :
    let law := joint d q
    let says := outcome d plan en (player c)
    law.probability (fun x => Valid d x ∧ says false x) ≤
      law.probability (fun x => Valid d x ∧ says true x) + ε := by
  let law := joint d q
  let says := outcome d plan en (player c)
  have changeGame : law.probability (says false) ≤ law.probability (says true) + ε :=
    (gen _ _ _ (product env) _ fit).1
  have within := Nat.le_trans (by decide : 1 ≤ 64) env.cost.depth
  have misses : law.probability (fun x => ¬ Valid d x ∧ says false x) =
      law.probability (fun x => ¬ Valid d x ∧ says true x) := by
    exact law.probability_congr fun x _ =>
      ⟨fun h => ⟨h.1,(common within plan en c (u := x.1) h.1 (tape x)).mp h.2⟩,
       fun h => ⟨h.1,(common within plan en c (u := x.1) h.1 (tape x)).mpr h.2⟩⟩
  rw [law.probability_split (says false) (Valid d),law.probability_split (says true) (Valid d),
    misses,Rat.add_assoc _ _ ε,Rat.add_comm _ ε,← Rat.add_assoc] at changeGame
  exact Rat.add_le_add_right.mp changeGame

public theorem captured (env : Conditional.Environment d plan en q)
    (gen : GeneratorSecurity d plan en q.generator ε) (a : d.Attacker)
    {code : Authority.Lookup.Code} (room : charge q.endpoint code.length ≤ q.work) :
    d.law.probability (CapturedNonce d plan en a (fun _ => Accept code)) ≤
      (joint d q).probability (fun x => Accept code x.2.1) + ε := by
  have within := Nat.le_trans (by decide : 1 ≤ 64) env.cost.depth
  let c := check (offset plan en) q.endpoint code
  refine Rat.le_trans (transport_bound env a (fun _ => Accept code) (k := 1)
    (by decide) within) ?_
  refine Rat.le_trans ?_ (Rat.le_trans (gap env gen c (fits env room)) (Rat.add_le_add_right.mpr ?_))
  · rw [← (product env).2.1]
    apply Origins.event_le
    rintro x hx ⟨bs,yes,req⟩
    have len : (tape x).length = q.draws := (product env).1.1 x hx
    have space := env.cost.draws
    have long : 32 ≤ (tape x).length := by omega
    have ready : Ready d x.1 bs := req.2.2.2
    have hu := ((trial_support _ _ _).mp hx).1
    exact ⟨⟨bs,ready⟩,(decision within ready long plan en c false).mpr
      ((correct env hu req.1 code).mpr yes)⟩
  · apply Origins.event_le
    rintro ⟨u,bs,rest⟩ hx ⟨⟨out,ready⟩,hit⟩
    obtain ⟨hu,len,_⟩ := (trial_support _ _ _).mp hx
    change bs.length = 32 at len
    have long : 32 ≤ (bs++rest).length := by rw [List.length_append]; omega
    have ok := (decision within ready long plan en c true).mp hit
    change Reads c (Probe.aux d plan en u) ((bs++rest).take 32) at ok
    rw [List.take_left' len] at ok
    exact (correct env hu len code).mp ok

end TlsAuthentication.Foundations.Generator.Suffix
