module

public import TlsAuthentication.Foundations.GenExecInput
public import TlsAuthentication.Foundations.AlignRandom
import all TlsAuthentication.Foundations.OfferRead
import all TlsAuthentication.Foundations.OfferPrice
import all TlsAuthentication.Foundations.OfferReplay
import all TlsAuthentication.Foundations.OfferMask
import all TlsAuthentication.Foundations.ReplayInputBits
import all TlsAuthentication.Foundations.HelloDemand
import all TlsAuthentication.Foundations.GeneratorProbeWire
import all TlsAuthentication.Foundations.DrawScript
import all TlsAuthentication.Foundations.DrawOracle
import all TlsAuthentication.Foundations.ShareCasesReplay
import all TlsAuthentication.Targets.Client
import all tls.ClientComp

/-!
# A matched offer completes its draw schedule and fixes the nonce

An incomplete ideal schedule introduces a failure marker where the
real offer requires a success. The first successful public response
is the random field of the first ClientHello, even on retry.
-/

namespace TlsAuthentication.Foundations.Generator.Machine
open Targets Composition Experiment Circuit Spec.TlsConn Recorder.Progress
open Origins.ShareCases (replay)

variable {Ω S : Type} {d : Deployment Ω S} {plan : ServicePlan S}
  {en : Enrollment Ω} {q : Resources} {u v : Ω} {a : d.Attacker}
  {view : Observation} {last : Spec.TlsConn.State} {t : Trace} {b : Wire} {w : Flight}
  {xs : List Reply} {n : Nat} {bs : Bytes}

private theorem enough (same : ReplayInput.Same (responses false [] (offerRow 1 xs))
    (masked ((xs.map Prod.fst).map ticket) n bs)) : xs.length ≤ n := by
  induction xs generalizing n bs with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    cases n with
    | zero =>
      have mismatch : true = false := same 0
      contradiction
    | succ n =>
      simp only [masked,List.map_cons,List.length_cons,Nat.succ_sub_succ,List.take_succ_cons,
        offerRow,responses,answer,↓reduceIte,Bool.false_eq_true,List.drop_nil,List.cons_append,
        List.append_assoc] at same
      obtain ⟨_,rest⟩ := ReplayInput.octetList (ReplayInput.cons same).2
      exact Nat.succ_le_succ (ih (n := n) (bs := bs.drop x.1.2) rest)

public theorem match_count (env : Conditional.Environment d plan en q)
    (hu : d.law.support u) (hv : d.law.support v)
    (demand : xs.map Prod.fst = requests (d.publicInput u).cfg)
    (same : ReplayInput.Same (Generator.sent d plan en u xs) (supplied d plan en v n bs)) :
    (requests (d.publicInput v).cfg).length ≤ n := by
  simp only [Generator.sent,supplied,Probe.aux,List.append_assoc] at same
  obtain ⟨profile,_,more⟩ := env.registry.replay_prefix hu hv same
  obtain ⟨_,tail⟩ := ReplayInput.octetList more
  rw [schedule,← profile,← demand] at tail
  rw [← profile,← demand,List.length_map]
  exact enough tail

public theorem match_nonce (env : Conditional.Environment d plan en q)
    (hu : d.law.support u) (hv : d.law.support v)
    (cap : Captured (Recorder.instrument Recorder.actual) d.address (d.game.sample a u)
      view last t b w)
    (pref : xs.map event <+: t)
    (demand : xs.map Prod.fst = requests (d.publicInput u).cfg)
    (same : ReplayInput.Same (Generator.sent d plan en u xs) (supplied d plan en v n bs)) :
    Origins.firstRandom b = bs.take 32 := by
  obtain ⟨_,_,equal⟩ := decode_offer env hu hv demand same
  obtain ⟨rest,first⟩ := Origins.ideal_first_draw cap.2.2.2.2.2.2.1
  obtain ⟨more,full⟩ := pref
  rw [equal,schedule,requests,List.map_cons,replay,List.map_cons,List.cons_append] at full
  have sameHead : Step.action (.draw .publicDrbg 32) (Origins.firstRandom b) =
      Step.action (.draw .publicDrbg 32) (bs.take 32) :=
    (List.cons.inj (first.symm.trans full.symm)).1
  exact congrArg (fun step : Step => match step with
    | .action (.draw _ _) reply => reply
    | _ => []) sameHead

end TlsAuthentication.Foundations.Generator.Machine
