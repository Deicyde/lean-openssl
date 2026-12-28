module

public import TlsAuthentication.Foundations.SignaturePayload
public import TlsAuthentication.Foundations.SignatureInput
public import TlsAuthentication.Foundations.MoveTable
public import TlsAuthentication.Foundations.SampledSignature

/-!
# Reducing selected captures to verification under the published key

Group selected samples by the public input. For each required group,
pick the output of one of its actual captured verification calls. All
members of the group have the same directory. The signature game tests
the public verification predicate, so that output suffices throughout
the group. Both the selection table and its work are fixed before sampling.
-/

namespace TlsAuthentication.Foundations.Signatures
open Targets Composition Experiment Circuit
open scoped Classical

variable {Ω S : Type} {d : Deployment Ω S} {plan : ServicePlan S}
  {en : Enrollment Ω} {q : Resources} {r : Recorder} {a : d.Attacker}

/-- The selected answer was read from a qualifying actual reference flight. -/
private def fromCapture (d : Deployment Ω S) (r : Recorder) (a : d.Attacker)
    (P : Ω → Prop) (p : PublicInput) (m : Oracle.Move) : Prop :=
  ∃ ω, d.law.support ω ∧ P ω ∧ d.publicInput ω = p ∧ ∃ v last t b w,
    Captured r d.address (d.game.sample a ω) v last t b w ∧ Copies p w m

private noncomputable def pick (d : Deployment Ω S) (r : Recorder) (a : d.Attacker)
    (P : Ω → Prop) (p : PublicInput) : Oracle.Move :=
  if h : ∃ m, fromCapture d r a P p m then Classical.choose h else ⟨0,0,[],[]⟩

@[expose] public def indexWidth (q : Resources) : Nat := q.endpoint.log2 + 1

private theorem picked (env : Conditional.Environment d plan en q)
    (r : Recorder) (a : d.Attacker) (P : Ω → Prop)
    (accepted : ∀ ω, d.law.support ω → P ω →
      d.game.AtFlight r a (fun p _ _ _ w => p.Allows p.cfg.host w.key) ω)
    (ω : Ω) (hw : d.law.support ω) (hit : P ω) :
    let p := d.publicInput ω
    let m := pick d r a P p
    Oracle.Packed.Fits (indexWidth q) 146 65535 m ∧
      ∃ entry alg, p.directory[m.index]? = some entry ∧ scheme m.tag = some alg ∧
        Accepts entry.key alg m.left m.right := by
  obtain ⟨v,_,_,_,last,t,b,w,cap,allowed⟩ := accepted ω hw hit
  obtain ⟨m,copy⟩ := captured_copies cap allowed
  have someMove : ∃ m, fromCapture d r a P (d.publicInput ω) m :=
    ⟨m,ω,hw,hit,rfl,v,last,t,b,w,cap,copy⟩
  have actual : fromCapture d r a P (d.publicInput ω) (pick d r a P (d.publicInput ω)) := by
    rw [pick,dite_eq_left someMove]
    exact Classical.choose_spec someMove
  obtain ⟨_,_,_,_,_,_,_,_,_,other,read⟩ := actual
  obtain ⟨tag,idx,len,left,right,g,alg,entry,_,schemeOK,ok⟩ := copies_verified other read
  have size := directory_length env.cost hw
  have fits : q.endpoint < UInt8.size ^ indexWidth q :=
    Nat.lt_of_lt_of_le Nat.lt_log2_self (Nat.pow_le_pow_left (by decide : 2 ≤ UInt8.size) _)
  exact ⟨⟨tag, Nat.lt_trans (Nat.lt_of_lt_of_le idx size) fits, left,right,
    by rcases len with eq | eq <;> omega, by omega⟩,g,alg,entry,schemeOK,ok⟩

@[expose] public noncomputable def publicRows (d : Deployment Ω S) (P : Ω → Prop) : List Bits :=
  Oracle.Packed.keys d.law (fun ω => initialBits (d.publicInput ω)) P

@[expose] public def tableWork (q : Resources) (n : Nat) : Nat :=
  Oracle.Packed.work q.endpoint (indexWidth q) 146 65535 n

/-- Finite realization for any selection of authorized samples. The
numerical comparison to the primitive's work limit is separate. -/
public theorem finite_selection (env : Conditional.Environment d plan en q)
    (r : Recorder) (a : d.Attacker) (P : Ω → Prop)
    (accepted : ∀ ω, d.law.support ω → P ω →
      d.game.AtFlight r a (fun p _ _ _ w => p.Allows p.cfg.host w.key) ω) :
    ∃ p, Oracle.Eligible ⟨tableWork q (publicRows d P).length,0,0⟩ p ∧
      ∀ ω, d.law.support ω → P ω →
        Win d.server (d.initial ω) (d.publicInput ω)
          (plan.signCoins (d.initial ω)) plan.slots p := by
  let input := fun ω => initialBits (d.publicInput ω)
  let out := fun ω => pick d r a P (d.publicInput ω)
  have fits (ω : Ω) (hw : d.law.support ω) : (input ω).length ≤ q.endpoint := by
    have h := env.cost.size.material ω hw
    simp only [authorityInput,List.length_append] at h
    change (initialBits (d.game.publicInput ω)).length ≤ q.endpoint
    omega
  obtain ⟨p,price,works⟩ := Oracle.Packed.select d.law input P q.endpoint (indexWidth q)
    146 65535 out fits (fun ω hw h => (picked env r a P accepted ω hw h).1)
    (by
      intro u v hu hv same _ _
      exact congrArg (pick d r a P) (input_eq env.registry hu hv same))
  refine ⟨p,price,?_⟩
  intro ω hw h
  obtain ⟨entry,alg,found,schemeOK,valid⟩ := (picked env r a P accepted ω hw h).2
  unfold Win
  rw [works ω hw h State (query d.server (d.initial ω) (d.publicInput ω)
    (plan.signCoins (d.initial ω)) plan.slots) {}]
  exact ⟨entry,alg,found,schemeOK,by simp,by simp,valid⟩

end TlsAuthentication.Foundations.Signatures
