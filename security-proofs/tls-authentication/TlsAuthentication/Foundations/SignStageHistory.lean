module

public import TlsAuthentication.Foundations.SignRunDispatch
public import TlsAuthentication.Foundations.SignBitsContact
public import TlsAuthentication.Foundations.SignSourcePrefix
import all TlsAuthentication.Foundations.SignSynthesisRound
import all TlsAuthentication.Targets.Game
import all TlsAuthentication.Targets.Adversary
import all Spec

/-!
# The actual network input at a signing-game stage

Choose a completed observation from the support witness. Determinism
makes this choice irrelevant. A position beyond the last executed
network instruction is absent. These semantic inputs are used to
specify the circuit outputs and are not supplied to the player.
-/

namespace TlsAuthentication.Foundations.Signatures.Order.Observed
open Targets Circuit Composition Experiment Spec.TlsConn
open Online (Supported live needed)

variable {Ω S : Type} {d : Deployment Ω S} {plan : ServicePlan S} {en : Enrollment Ω}
  {q : Resources} {a : d.Attacker} {z : Advice d}
  {i : Nat} {r : Round} {x : Observation} {past : Bits} {f : Source.Frame S}

@[expose] public noncomputable def presentAt (i : Nat) (u : Supported d plan q a z) : Option Bits :=
  let x := u.property.2.2.2.choose
  (Source.positions d a u.val x)[i]?.map Source.Frame.past

public theorem presentAt_eq (i : Nat) (u : Supported d plan q a z) {x : Observation}
    (done : execute (spec d.address) (d.game.sample a u.val).input = .done x) :
    presentAt i u = (Source.positions d a u.val x)[i]?.map Source.Frame.past := by
  have unique := Spec.Partial.done.inj (u.property.2.2.2.choose_spec.1.symm.trans done)
  unfold presentAt
  rw [unique]

public theorem stage_dispatch (env : Conditional.Environment d plan en q)
    (u : Supported d plan q a z) (round : a.val[i]? = some r) :
    Source.Same (d.publicInput u.val)
      (ServiceRun.dispatch plan (d.publicInput u.val) z.1 a.val i r (presentAt i u)) (needed i u) := by
  obtain ⟨_,done,_⟩ := u.property.2.2.2
  rw [presentAt_eq i u done]
  exact ServiceRun.dispatch_needed env u done round

public theorem stage_start (env : Conditional.Environment d plan en q)
    (u : Supported d plan q a z) (_round : a.val[0]? = some r) :
    presentAt 0 u = some (live 0 u) := by
  obtain ⟨_,done,_⟩ := u.property.2.2.2
  rw [presentAt_eq 0 u done,Source.first_position env u.property.1 u.property.2 done,
    live,Synthesis.tape_eq _ u.property.2 done]
  simp only [feed,replies,List.take_zero,List.flatMap_nil,List.append_nil,Option.map_some]

/-- A reached disclosure must have passed the original directory check.
The raw handle is bounded even if a key has several aliases. -/
public theorem stage_reveal (env : Conditional.Environment d plan en q)
    (u : Supported d plan q a z) (round : a.val[i]? = some r)
    (here : presentAt i u = some past) (tag : Source.control r past = 6) :
    Source.index r past ≤ q.endpoint := by
  obtain ⟨view,done,_⟩ := u.property.2.2.2
  rw [presentAt_eq i u done] at here
  obtain ⟨frame,pos,rfl⟩ := Option.map_eq_some_iff.mp here
  obtain ⟨_,_,step⟩ := (Source.tracks_actual env.server u.property.1 a view).read round pos
  cases step with
  | client small => omega
  | server h => omega
  | reveal g _ found =>
    have bound := (List.getElem?_eq_some_iff.mp found).choose
    exact Nat.le_trans (Nat.le_of_lt bound) (directory_length env.cost u.property.1)

public theorem stage_inactive (env : Conditional.Environment d plan en q)
    (u : Supported d plan q a z) (round : a.val[i]? = some r)
    (no : ¬ BitsTest.Contact i u) :
    (ServiceRun.dispatch plan (d.publicInput u.val) z.1 a.val i r (presentAt i u)).tag = 7 := by
  have idleAt := BitsTest.inactive env (List.getElem?_eq_some_iff.mp round).choose u no
  rw [(stage_dispatch env u round).1,idleAt]
  rfl

/-- A reached server packet only uses the signing game if the service
actually reads the signing block. This includes a failed signing call. -/
public theorem stage_server_idle (env : Conditional.Environment d plan en q)
    (u : Supported d plan q a z)
    (done : execute (spec d.address) (d.game.sample a u.val).input = .done x)
    (round : a.val[i]? = some r) (pos : (Source.positions d a u.val x)[i]? = some f)
    (tag : Source.control r f.past = 5)
    (unread : ¬ Order.Reads d.server plan f.state (Source.index r f.past) (Source.packet r f.past)) :
    (ServiceRun.dispatch plan (d.publicInput u.val) z.1 a.val i r (presentAt i u)).tag = 7 := by
  apply stage_inactive env u round
  rintro ⟨_,_,_,run,other,frame,contact⟩
  cases Spec.Partial.done.inj (done.symm.trans run)
  cases Option.some.inj (round.symm.trans other)
  cases Option.some.inj (pos.symm.trans frame)
  rcases contact with ⟨reveal,_⟩ | ⟨_,read⟩
  · omega
  exact unread read

end TlsAuthentication.Foundations.Signatures.Order.Observed
