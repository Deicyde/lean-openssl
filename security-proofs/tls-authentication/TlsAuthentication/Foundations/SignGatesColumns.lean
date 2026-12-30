module

public import TlsAuthentication.Foundations.SignGatesQuery
public import TlsAuthentication.Foundations.SignGatesOutput
public import TlsAuthentication.Foundations.CaGateAnswer
import all TlsAuthentication.Foundations.SignRunHead
import all TlsAuthentication.Foundations.SignObsFields
import all TlsAuthentication.Foundations.SignObsCompile
import all TlsAuthentication.Foundations.SignBitsFields
import all TlsAuthentication.Foundations.SignBitsLogic
import all TlsAuthentication.Foundations.SignBitsClamp
import all TlsAuthentication.Foundations.SignOnlineBill

/-! # Shared instructions charged by operand lengths on the signing oracle tape -/

namespace TlsAuthentication.Foundations.Signatures.Order.Observed
open Targets Circuit Authority.Lookup BitsTest
open Authority.Machine (Components Responds compute_suffix gate_count_fee trim_prefix)
open Authority.Packet.Fragments (fee)
open Online (Supported live needed)

variable {Ω S A : Type} {d : Deployment Ω S} {plan : ServicePlan S} {en : Enrollment Ω}
  {q : Resources} {a : d.Attacker} {z : Advice d} {depth base i : Nat}
  {row : A → Supported d plan q a z} {codes : Components}

private theorem columns_same {src : A → Bits} {p : A → PublicInput} {m n : A → Oracle.Move} {idx : A → Nat}
    (agree : ∀ u, Source.Same (p u) (m u) (n u))
    (easy : Simple src (columns q m idx) depth) :
    Simple src (columns q n idx) depth := by
  have read := easy
  have tags : (fun u => (m u).tag) = (fun u => (n u).tag) :=
    funext fun u => (agree u).1
  have left (u : A) (used : UsesBody (n u)) :
      UsesBody (m u) ∧ (m u).left = (n u).left := by
    exact ⟨by rwa [UsesBody,(agree u).1],
      (((agree u).2.resolve_left used.1).2.resolve_left used.2)⟩
  unfold columns at read ⊢
  rw [tags] at read
  intro bit mem
  rcases List.mem_append.mp mem with fixed | body
  · rcases List.mem_append.mp fixed with tag | index
    · exact read _ (List.mem_append_left _ (List.mem_append_left _ tag))
    obtain ⟨digit,member,rfl⟩ := List.mem_map.mp index
    refine ServiceRun.reuse (read _ (List.mem_append_left _
      (List.mem_append_right _ (List.mem_map.mpr ⟨digit,member,rfl⟩)))) ?_
    intro u yes
    exact ⟨⟨fun eq => yes.1 ((agree u).1.symm.trans eq),yes.2⟩,rfl⟩
  obtain ⟨digit,member,rfl⟩ := List.mem_map.mp body
  have pick {b} (yes : b ∈ wide m :: digest m) :=
    read _ (List.mem_append_right _ (List.mem_map.mpr ⟨b,yes,rfl⟩))
  rcases List.mem_cons.mp member with rfl | digestBit
  · refine ServiceRun.reuse (pick List.mem_cons_self) ?_
    intro u yes
    exact ⟨⟨(left u yes.1).1,trivial⟩,by simp only [restrict,wide,(left u yes.1).2]⟩
  obtain ⟨j,jmem,entry⟩ := List.mem_flatMap.mp digestBit
  obtain ⟨b,bmem,rfl⟩ := List.mem_map.mp entry
  refine ServiceRun.reuse (pick (List.mem_cons_of_mem _ (List.mem_flatMap.mpr
    ⟨j,jmem,List.mem_map.mpr ⟨b,bmem,rfl⟩⟩))) ?_
  intro u yes
  obtain ⟨on,eq⟩ := left u yes.1
  refine ⟨⟨on,?_⟩,?_⟩
  · simp only [BitsTest.octet,eq]
    exact yes.2
  simp only [restrict,BitsTest.octet,eq]

/-- Charge exactly the description of the shared computation. Each additional
bit may read a bounded decision tree over its output wires. -/
@[expose] public def Measured (src : A → Bits) (cols : List (Bit A)) (depth base : Nat) :=
  ∃ first : Code, fee first ≤ base ∧ Simple (fun u => gates (src u) first) cols depth

@[expose] public def MeasuredHead (row : A → Supported d plan q a z) (i depth base : Nat) :=
  ∃ idx, Resolves (publicAt row) q (needed i ∘ row) idx ∧
    Measured (live i ∘ row) (columns q (needed i ∘ row) idx) depth base

public theorem measured_queries (env : Conditional.Environment d plan en q)
    (ex : Responds codes.exchange) (routes : RoutesAtVisits d plan codes) (hi : i < a.val.length)
    (test : Measured (live i ∘ row) (controls q (queriesWith codes row i)) depth base) :
    MeasuredHead row i depth base := by
  obtain ⟨first,paid,read⟩ := test
  have agree := fun u => queryWith_exact env ex routes hi (row u)
  refine ⟨fun u => (queriesWith codes row i u).index,?_,first,paid,
    columns_same (p := publicAt row) (m := queriesWith codes row i)
      (fun u => (agree u).2) read⟩
  intro u active
  exact ⟨(agree u).1.2.1,((agree u).2.2.resolve_left active).1⟩

@[expose] public noncomputable def answersWith (codes : Components)
    (row : A → Supported d plan q a z) :=
  resultWith d.address d.limits codes plan.slots a.val z.1 z.2 ∘ live a.val.length ∘ row

public theorem measured_last (env : Conditional.Environment d plan en q)
    (ex : Responds codes.exchange) (routes : RoutesAtVisits d plan codes)
    (test : Measured (live a.val.length ∘ row) (controls q (answersWith codes row)) depth base)
    (bytes : Measured (live a.val.length ∘ row) (right 2048 (answersWith codes row)) depth base) :
    MeasuredHead row a.val.length depth base ∧
    Measured (live a.val.length ∘ row) (right 2048 (needed a.val.length ∘ row)) depth base := by
  have copy : answersWith codes row = outputs row := funext fun u =>
    resultWith_eq env ex routes (row u)
  rw [copy] at test bytes
  have same := fun u => result_exact env (row u)
  have rightEq : (fun u => (outputs row u).right) =
      (fun u => ((needed a.val.length ∘ row) u).right) := funext fun u => (same u).2.2
  unfold right at bytes
  rw [rightEq] at bytes
  obtain ⟨first,paid,read⟩ := test
  refine ⟨⟨fun u => (outputs row u).index,?_,first,paid,
    columns_same (p := publicAt row) (m := outputs row) (fun u => (same u).2.1) read⟩,bytes⟩
  intro u active
  exact ⟨(same u).1,((same u).2.1.2.resolve_left active).1⟩

end TlsAuthentication.Foundations.Signatures.Order.Observed
