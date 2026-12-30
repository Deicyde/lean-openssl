module

public import TlsAuthentication.Foundations.SignStageReach
public import TlsAuthentication.Foundations.SignSourceLink
import all TlsAuthentication.Foundations.SignOnlineLast
import all TlsAuthentication.Foundations.SignGeneralScript
import all TlsAuthentication.Foundations.SignOnline
import all TlsAuthentication.Foundations.SignSynthesisRound
import all TlsAuthentication.Targets.Game
import all TlsAuthentication.Experiment
import all Spec

/-!
# Every executed disclosure has a successor

The last executed instruction is a successful connect. Its signing
row is idle, so a disclosure always precedes another frame. In the
signing experiment the disclosed field has one extra success bit.
-/

namespace TlsAuthentication.Foundations.Signatures.Order.Observed
open Targets Circuit Composition Experiment Spec.TlsConn Targets.Recorder
open Online (Supported live needed)

variable {Ω S : Type} {d : Deployment Ω S} {plan : ServicePlan S} {en : Enrollment Ω}
  {q : Resources} {a : d.Attacker} {z : Advice d} {x : Observation}

private theorem next_reveal (env : Conditional.Environment d plan en q)
    (u : Supported d plan q a z) {i : Nat} {r : Round} {f : Source.Frame S}
    (done : execute (spec d.address) (d.game.sample a u.val).input = .done x)
    (round : a.val[i]? = some r) (here : (Source.positions d a u.val x)[i]? = some f)
    (tag : Source.control r f.past = 6) :
    ∃ next, (Source.positions d a u.val x)[i+1]? = some next := by
  obtain ⟨v,run,yes,_⟩ := u.property.2.2.2
  cases Spec.Partial.done.inj (done.symm.trans run)
  obtain ⟨front,eq⟩ := Online.stop_client d.server plan (d.game.script a u.val) (d.initial u.val)
    [] [] (execute_iff.mp done).1 yes
  change actualRows d plan a u.val x = front ++ [skip] at eq
  have path := Source.tracks_actual env.server u.property.1 a x
  have len := path.length
  rw [eq,List.length_append,List.length_singleton] at len
  have bound := (List.getElem?_eq_some_iff.mp here).choose
  have before : i < front.length := by
    apply Nat.lt_of_le_of_ne (by omega)
    intro final
    obtain ⟨row,hit,step⟩ := path.read round here
    rw [eq,List.getElem?_append_right (by omega),final,Nat.sub_self] at hit
    have same : row = skip := (Option.some.inj hit).symm
    cases step with
    | client low => omega
    | server high => omega
    | reveal g _ found =>
      have ok : ∃ h ∈ (d.publicInput u.val).directory, h.key = g.key :=
        ⟨g,List.mem_of_getElem? found,rfl⟩
      simp only [disclose,ite_eq_left ok] at same
      cases same
  exact ⟨_,List.getElem?_eq_getElem (by omega)⟩

public theorem after_reveal (env : Conditional.Environment d plan en q)
    (u : Supported d plan q a z) {i : Nat} {r : Round} {bs : Bits}
    (round : a.val[i]? = some r) (here : presentAt i u = some bs)
    (tag : Source.control r bs = 6) :
    ∃ more : Bits, presentAt (i+1) u = some (bs ++ more) ∧
      live (i+1) u = live i u ++ (true :: more) := by
  obtain ⟨v,done,_⟩ := u.property.2.2.2
  rw [presentAt_eq i u done] at here
  obtain ⟨frame,pos,rfl⟩ := Option.map_eq_some_iff.mp here
  obtain ⟨next,after⟩ := next_reveal env u done round pos tag
  obtain ⟨more,wire,tape⟩ := Source.align_disclosure env u.property.1 u.property.2
    done round pos after tag
  refine ⟨more,?_,?_⟩
  · rw [presentAt_eq _ u done,after,Option.map_some,wire]
  rw [live,live,Synthesis.tape_eq _ u.property.2 done,Synthesis.tape_eq _ u.property.2 done]
  exact tape

end TlsAuthentication.Foundations.Signatures.Order.Observed
