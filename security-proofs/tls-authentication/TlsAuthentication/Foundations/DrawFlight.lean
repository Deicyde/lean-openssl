module

public import TlsAuthentication.Foundations.DrawBound
public import TlsAuthentication.Foundations.SelectiveSession
public import TlsAuthentication.Foundations.SessionGeneralExchange
import all TlsAuthentication.Foundations.OriginsWire
import all TlsAuthentication.Targets.Records
import all TlsAuthentication.Targets.Client
import all tls.Connection.State
import all Spec

/-! # First random bounds for any complete and record-faithful recorder -/

namespace TlsAuthentication
open Targets Composition Experiment Spec.TlsConn
open Foundations Foundations.Origins

namespace Targets
variable {addr : Vector UInt8 4} {r r' : Recorder} {x : Sample} {v : Observation}
  {last last' : State} {t t' : Trace} {b b' : Wire} {w w' : Flight}

/-- Independent clear-record cuts give the same initial offer, even
if they stop at different points in the client's output stream. -/
public theorem Captured.agree_offer (h : Captured r addr x v last t b w)
    (h' : Captured r' addr x v last' t' b' w') (bio : b.FromBIO v last w)
    (bio' : b'.FromBIO v last' w') : b.clientHello = b'.clientHello := by
  have same := h.1.unique h'.1
  subst last'
  obtain ⟨_,_,front,rest,_,_,_,eq,parsed⟩ := bio
  obtain ⟨_,_,front',rest',_,_,_,eq',parsed'⟩ := bio'
  have raw := eq.symm.trans eq'
  let n := (front ++ rest).length
  obtain ⟨_,one⟩ := scan_prefix parsed rest n (by
    unfold n; rw [List.length_append]; exact Nat.le_add_right _ _)
  obtain ⟨_,two⟩ := scan_prefix parsed' rest' n (by
    unfold n; rw [raw,List.length_append]; exact Nat.le_add_right _ _)
  rw [raw,two] at one
  simp only [Wire.outboundClear,List.append_assoc] at one
  exact (split_message one.symm).1

end Targets

namespace Foundations.Generator
variable {Ω S : Type} {d : Deployment Ω S} {plan : ServicePlan S} {en : Enrollment Ω}
  {q : Resources} {e : Advantages} {r : Recorder}
  {T : PublicInput → History → Spec.TlsConn.State → Wire → Flight → Prop}
  {a : d.Attacker} {P : Circuit.Bits → Bytes → Prop}

/-- Only a claim about the first nonce and the game's public input on
the selected runs. No generator game or choice of API part appears. -/
@[expose] public def CoversFlight (d : Deployment Ω S) (plan : ServicePlan S)
    (en : Enrollment Ω) (q : Resources) (r : Recorder) (a : d.Attacker)
    (T : PublicInput → History → Spec.TlsConn.State → Wire → Flight → Prop)
    (P : Circuit.Bits → Bytes → Prop) : Prop :=
  ∀ ω, d.law.support ω → ¬ Meter.Overrun d q.draws a ω →
    ∀ view, Composition.execute (spec d.address) (d.game.sample a ω).input = .done view →
    (Call.connect,Result.ret 1) ∈ view.log → Fresh (d.publicInput ω) (d.game.log a ω view) →
    ∀ last t b w, Captured r d.address (d.game.sample a ω) view last t b w →
      T (d.publicInput ω) (d.game.log a ω view) last b w →
      P (Probe.aux d plan en ω) (firstRandom b)

public theorem capture_le (env : Conditional.Environment d plan en q) (hr : Recording d r)
    (cover : CoversFlight d plan en q r a T P) :
    d.law.probability (fun ω => ¬ Meter.Overrun d q.draws a ω ∧ d.game.AtFlight r a T ω) ≤
      d.law.probability (CapturedNonce d plan en a P) := by
  have full := Recorder.actual_recording d env.clock env.framing
  have le := d.law.probability_le_add
    (P := fun ω => ¬ Meter.Overrun d q.draws a ω ∧ d.game.AtFlight r a T ω)
    (Q := CapturedNonce d plan en a P) (Bad := fun _ => False) (by
      rintro ω hw _ ⟨within,view,done,yes,fresh,last,t,b,w,cap,test⟩
      obtain ⟨sent,world⟩ := (acceptance_iff (p := (d.game.sample a ω).schedule) (past := [])
        (execute_iff.mp done).1).mpr yes
      obtain ⟨last',t',b',w',cap'⟩ := full.all a ω view sent hw done world
      have original := hr.records a ω view sent last t b w hw done world cap
      have copied := full.records a ω view sent last' t' b' w' hw done world cap'
      have eq := cap.agree_offer cap' original copied
      refine ⟨view,last',t',b',w',done,cap',?_⟩
      unfold firstRandom
      rw [← eq]
      exact cover ω hw within view done yes fresh last t b w cap test)
  rwa [d.law.probability_false,Rat.add_zero] at le

public theorem detector_omission (env : Conditional.Environment d plan en q) (hr : Recording d r)
    (gen : GeneratorSecurity d plan en q.generator e.generator)
    (hash : TranscriptHashSecurity (q.limits 1) e.hash)
    (c : Oracle.Instruction) (work : Oracle.Eligible q.generator (detector c))
    (reject : ∀ ω, d.law.support ω →
      ¬ Oracle.guess (Oracle.eval c (Probe.aux d plan en ω ++ [false])))
    (paid : ∀ ω, d.law.support ω → TwoSlices (q.limits 1) e.hash (reads c (Probe.aux d plan en ω)))
    (cover : CoversFlight d plan en q r a SignedOmission (reads c)) :
    d.law.probability (fun ω => ¬ Meter.Overrun d q.draws a ω ∧
      d.game.AtFlight r a SignedOmission ω) ≤ e.generator + 2 * e.hash :=
  Rat.le_trans (capture_le env hr cover) (captured_detector env gen hash a c work reject paid)

end Foundations.Generator
end TlsAuthentication
