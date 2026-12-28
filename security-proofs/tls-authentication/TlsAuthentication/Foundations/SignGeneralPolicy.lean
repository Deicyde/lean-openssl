module

public import TlsAuthentication.Foundations.SignGeneralWires

/-! # One deterministic request function on all supported accepting executions

The function takes only a round number and the zero-filled public
wire function. No seed, private key, signing block or future answer is
provided to it. This is a specification for circuit synthesis. The
existence of a function does not give a gate-count bound.
-/

namespace TlsAuthentication.Foundations.Signatures.Order
open Targets Targets.Recorder Composition Experiment Circuit Spec.TlsConn
open scoped Classical

variable {Ω S : Type} {d : Deployment Ω S} {plan : ServicePlan S}
  {en : Enrollment Ω} {q : Resources} {a : d.Attacker} {z : Advice d}
  {u v : Ω} {x y : Observation} {w w' : Flight} {i : Nat}

@[expose] public def Recorded (d : Deployment Ω S) (plan : ServicePlan S) (a : d.Attacker)
    (z : Advice d) (u : Ω) (x : Observation) (w : Flight) : Prop :=
  d.law.support u ∧ advice d plan u = z ∧
  execute (spec d.address) (d.game.sample a u).input = .done x ∧
  (Call.connect,Result.ret 1) ∈ x.log ∧
  ∃ last t b, Captured (instrument actual) d.address (d.game.sample a u) x last t b w

@[expose] public noncomputable def feed (d : Deployment Ω S) (plan : ServicePlan S)
    (a : d.Attacker) (u : Ω) (x : Observation) (i : Nat) : Bits :=
  initialBits (d.publicInput u) ++ replies (calls d plan a u x) i

@[expose] public noncomputable def target (d : Deployment Ω S) (plan : ServicePlan S)
    (a : d.Attacker) (u : Ω) (x : Observation) (w : Flight) (i : Nat) : Oracle.Move :=
  nextMove (calls d plan a u x) (terminal (d.publicInput u) w) i

public theorem deterministic (env : Conditional.Environment d plan en q)
    (left : Recorded d plan a z u x w) (right : Recorded d plan a z v y w')
    (eq : ReplayInput.Same (feed d plan a u x i) (feed d plan a v y i)) :
    target d plan a u x w i = target d plan a v y w' i := by
  obtain ⟨hu,adv,run,ok,last,t,b,cap⟩ := left
  obtain ⟨hv,adv',run',ok',other,t',b',cap'⟩ := right
  obtain ⟨pub,tail⟩ := tape_input env.registry hu hv eq
  have sync := consistent env hu hv pub (adv.trans adv'.symm) run run' cap cap'
  apply Consistent.next (sync.map (fun same => by rw [same,pub])) _ _ tail
  · exact (pad (actual_valid env hu adv run ok) _).framed
  exact (pad (actual_valid env hv adv' run' ok') _).framed

private def RequestedAt (d : Deployment Ω S) (plan : ServicePlan S) (a : d.Attacker)
    (z : Advice d) (i : Nat) (bits : Nat → Bool) (m : Oracle.Move) : Prop :=
  ∃ u x w, Recorded d plan a z u x w ∧ wire (feed d plan a u x i) = bits ∧
    target d plan a u x w i = m

/-- Total extension off the support, using a no-op for impossible inputs. -/
public noncomputable def policy (d : Deployment Ω S) (plan : ServicePlan S) (a : d.Attacker)
    (z : Advice d) (i : Nat) (bits : Nat → Bool) : Oracle.Move :=
  if h : ∃ m, RequestedAt d plan a z i bits m then Classical.choose h else idle

public theorem policy_eq (env : Conditional.Environment d plan en q)
    (recorded : Recorded d plan a z u x w) (i : Nat) :
    policy d plan a z i (wire (feed d plan a u x i)) = target d plan a u x w i := by
  have h : ∃ m, RequestedAt d plan a z i (wire (feed d plan a u x i)) m :=
    ⟨_,u,x,w,recorded,rfl,rfl⟩
  rw [policy,dite_eq_left h]
  obtain ⟨v,y,w',other,eq,out⟩ := Classical.choose_spec h
  exact out.symm.trans (deterministic env other recorded (congrFun eq))

public theorem policy_final (env : Conditional.Environment d plan en q)
    (recorded : Recorded d plan a z u x w)
    (allowed : (d.publicInput u).Allows (d.publicInput u).cfg.host w.key) :
    Copies (d.publicInput u) w
      (policy d plan a z a.val.length (wire (feed d plan a u x a.val.length))) := by
  rw [policy_eq env recorded,target,nextMove,
    List.getElem?_eq_none (Nat.le_of_eq (calls_length _ _ _))]
  obtain ⟨_,_,_,_,_,_,_,cap⟩ := recorded
  exact terminal_copies cap allowed

end TlsAuthentication.Foundations.Signatures.Order
