module

public import TlsAuthentication.Foundations.GenExecOffer
public import TlsAuthentication.Foundations.GenExecSize
public import TlsAuthentication.Foundations.GenExecCost
public import TlsAuthentication.Foundations.SignBitsConflict
import all TlsAuthentication.Foundations.SessionUnion
import all TlsAuthentication.Targets.Client
import all tls.Random
import all HostComp
import all Partial

/-! # The live inputs to a single generator decision

Only inputs that arise in the two experiments are constrained. In
particular a stopped ideal query is represented by its actual failure
bits. The generator oracle exposes no secret success counter.
-/

namespace TlsAuthentication.Foundations.Generator.Machine
open Targets Composition Experiment Circuit Spec.TlsConn Spec.TlsClient Recorder.Progress
open Origins.ShareCases (replay)

variable {Ω S : Type} {d : Deployment Ω S} {plan : ServicePlan S} {en : Enrollment Ω}
  {q : Resources} {u v : Ω} {xs : List Reply} {n : Nat} {bs : Bytes} {a : d.Attacker}
open Signatures.Order.BitsTest

variable {Ξ : Type} {law : Law Ξ} {project : Ξ → Ω} {coins : Ξ → Bytes}
  {P : Ω → Prop} {ε : Rat} {depth base : Nat}

attribute [local irreducible] Rng.setup released

@[expose] public def Offered (d : Deployment Ω S) (q : Resources) (a : d.Attacker)
    (u : Ω) (xs : List Reply) : Prop :=
  ¬ Meter.Overrun d q.draws a u ∧
  ∃ view last t b w,
    Composition.execute (spec d.address) (d.game.sample a u).input = .done view ∧
    Captured (Recorder.instrument Recorder.actual) d.address
      (d.game.sample a u) view last t b w ∧
    xs.map event <+: t ∧ xs.map Prod.fst = requests (d.publicInput u).cfg

@[expose] public def OfferedBits (d : Deployment Ω S) (plan : ServicePlan S) (en : Enrollment Ω)
    (q : Resources) (a : d.Attacker) (P : Ω → Prop) (bits : Bits) : Prop :=
  ∃ u xs, d.law.support u ∧ P u ∧ Offered d q a u xs ∧ bits = Generator.sent d plan en u xs

@[expose] public def Provided (d : Deployment Ω S) (plan : ServicePlan S) (en : Enrollment Ω)
    (q : Resources) (v : Ω) (bs : Bytes) (bits : Bits) : Prop :=
  ∃ g, (Rng.setup ⟨d.address,(d.publicInput v).epoch⟩ (d.publicInput v).cfg).run.run
      (d.host v 0) = .done g ∧
    bits = supplied d plan en v
      (released d v {rng := g, ideal := List.replicate q.draws 0}
        (schedule (d.publicInput v).cfg)) bs

/-- A positive on the ideal side requires a complete real offer with
the same visible wires. This comparison includes zero extension. -/
@[expose] public def Linked (d : Deployment Ω S) (plan : ServicePlan S) (en : Enrollment Ω)
    (q : Resources) (a : d.Attacker) (P : Ω → Prop) (v : Ω) (bs : Bytes) : Prop :=
  ∃ left right, OfferedBits d plan en q a P left ∧ Provided d plan en q v bs right ∧
    ReplayInput.Same left right

public abbrev Row (d : Deployment Ω S) (plan : ServicePlan S) (en : Enrollment Ω)
    (q : Resources) (a : d.Attacker) (P : Ω → Prop) :=
  {z : Bits × Bool //
    (OfferedBits d plan en q a P z.1 ∧ z.2 = true) ∨
    (∃ v bs, d.law.support v ∧ bs.length = q.draws ∧ Provided d plan en q v bs z.1 ∧
      ¬ Linked d plan en q a P v bs ∧ z.2 = false)}

public theorem row_size (env : Conditional.Environment d plan en q)
    (r : Row d plan en q a P) : r.val.1.length ≤ q.endpoint*q.endpoint := by
  rcases r.property with ⟨⟨u,xs,hu,_,⟨_,_,_,_,_,_,_,cap,pref,demand⟩,eq⟩,_⟩ |
    ⟨v,bs,hv,_,⟨_,_,eq⟩,_⟩
  · rw [eq]
    exact sent_length env hu cap pref demand
  rw [eq]
  exact supplied_length env hv _ _

public theorem row_consistent {r s : Row d plan en q a P}
    (same : ReplayInput.Same r.val.1 s.val.1) : r.val.2 = s.val.2 := by
  rcases r.property with ⟨pos,rbit⟩ | ⟨v,bs,_,_,neg,no,rbit⟩ <;>
    rcases s.property with ⟨pos',sbit⟩ | ⟨v',bs',_,_,neg',no',sbit⟩
  · exact rbit.trans sbit.symm
  · exact (no' ⟨_,_,pos,neg',same⟩).elim
  · exact (no ⟨_,_,pos',neg,fun i => (same i).symm⟩).elim
  exact rbit.trans sbit.symm

end TlsAuthentication.Foundations.Generator.Machine
