module

public import TlsAuthentication.Foundations.SignObsCompile
public import TlsAuthentication.Foundations.SignBitsContact

/-!
# Inactive rounds have a constant signing instruction

All supported executions in this family require the idle query at
this position. Three constant wires suffice to set its tag to seven.
-/

namespace TlsAuthentication.Foundations.Signatures.Order.Observed
open Targets Circuit BitsTest
open Online (Supported live needed)

variable {Ω S A : Type} {d : Deployment Ω S} {plan : ServicePlan S} {en : Enrollment Ω}
  {q : Resources} {a : d.Attacker} {z : Advice d} {i depth base : Nat}
  {row : A → Supported d plan q a z}

public theorem idle_ask_exact (env : Conditional.Environment d plan en q)
    (hi : i < a.val.length) (off : ¬ BitsTest.Relevant row i) : Asked row i 52 := by
  let op : Oracle.Instruction := ⟨⟨[],#v[1,1,1],[],[],[]⟩,Online.blank⟩
  refine ⟨op,?_,?_⟩
  · unfold op; decide +kernel
  intro u
  rw [BitsTest.skipped env (Nat.le_of_lt hi) off u]
  exact Source.Same.idle rfl

public theorem idle_ask (env : Conditional.Environment d plan en q)
    (cap : Funded d.limits q depth base) (hi : i < a.val.length)
    (off : ¬ BitsTest.Relevant row i) : Asked row i (askBill q.endpoint depth base) := by
  obtain ⟨_,_,_⟩ := cap
  obtain ⟨op,size,same⟩ := idle_ask_exact env hi off
  have small : 52 ≤ bill q.endpoint 0 3 := by unfold bill; omega
  exact ⟨op,Nat.le_trans size (Nat.le_trans small (Nat.le_add_left _ _)),same⟩

end TlsAuthentication.Foundations.Signatures.Order.Observed
