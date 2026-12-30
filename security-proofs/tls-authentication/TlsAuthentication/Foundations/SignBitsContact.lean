module

public import TlsAuthentication.Foundations.SignBitsControl
public import TlsAuthentication.Foundations.SignSource
import all TlsAuthentication.Foundations.SignSynthesis
import all TlsAuthentication.Foundations.SignGeneralQuestion

/-! # Eliminate inactive positions directly from the recorded script

A position must actually disclose a registered key or reach the point
of reading a fresh signing block, in at least one selected execution.
The statement includes failed signatures and excludes early service
rejection, retry and an unsuccessful exchange. A client step of any
kind, even a connect, needs no signing-game computation at that step.
-/

namespace TlsAuthentication.Foundations.Signatures.Order.BitsTest
open Targets Circuit Authority.Lookup

open Online (Supported live needed)
variable {Ω S : Type} {d : Deployment Ω S} {plan : ServicePlan S} {en : Enrollment Ω}
  {q : Resources} {a : d.Attacker} {z : Advice d} {depth base width : Nat}

open Composition Experiment Targets.Recorder Spec.TlsConn
variable {A : Type} {row : A → Supported d plan q a z} {ε : Rat} {flag : Bool}

variable {i : Nat}

@[expose] public def Contact (i : Nat) (u : Supported d plan q a z) : Prop :=
  ∃ x r f, execute (spec d.address) (d.game.sample a u.val).input = .done x ∧
    a.val[i]? = some r ∧ (Source.positions d a u.val x)[i]? = some f ∧
    ((Source.control r f.past = 6 ∧
      ∃ g, (d.publicInput u.val).directory[Source.index r f.past]? = some g) ∨
     (Source.control r f.past = 5 ∧ Order.Reads d.server plan f.state
       (Source.index r f.past) (Source.packet r f.past)))

public theorem inactive (env : Conditional.Environment d plan en q)
    (hi : i < a.val.length) (u : Supported d plan q a z) (no : ¬ Contact i u) :
    needed i u = idle := by
  obtain ⟨ω,hw,hit⟩ := u
  obtain ⟨x,done,_⟩ := hit.2.2
  rw [needed,live,Synthesis.tape_eq _ hit done]
  change Source.atRound d plan a z ω x i = idle
  have pos := List.getElem?_eq_getElem hi
  cases h : (Source.positions d a ω x)[i]? with
  | none => exact Source.after_cut env hw hit done pos h
  | some f =>
    obtain ⟨reply,step,_⟩ := Source.actual env hw hit done pos h
    generalize eq : Source.atRound d plan a z ω x i = m at step ⊢
    cases step with
    | client => rfl
    | reveal g tag found => exact (no ⟨x,_,f,done,pos,h,.inl ⟨tag,g,found⟩⟩).elim
    | server tag =>
      have neg : ¬ Order.Reads d.server plan f.state
          (Source.index a.val[i] f.past) (Source.packet a.val[i] f.past) :=
        fun read => no ⟨x,_,f,done,pos,h,.inr ⟨tag,read⟩⟩
      rw [question,ite_eq_right neg]

@[expose] public def Relevant (row : A → Supported d plan q a z) (i : Nat) : Prop :=
  (i+1 < a.val.length ∧ ∃ u, Contact i (row u)) ∨ i = a.val.length

public theorem skipped (env : Conditional.Environment d plan en q)
    (hi : i ≤ a.val.length) (off : ¬ Relevant row i) (u : A) : needed i (row u) = idle := by
  have notEnd : i ≠ a.val.length := fun h => off (.inr h)
  by_cases last : i+1 = a.val.length
  · exact Online.last_idle env last _
  exact inactive env (by omega) (row u) (fun hit => off (.inl ⟨by omega,u,hit⟩))

end TlsAuthentication.Foundations.Signatures.Order.BitsTest
