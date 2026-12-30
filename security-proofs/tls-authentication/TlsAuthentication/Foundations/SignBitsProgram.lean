module

public import TlsAuthentication.Foundations.SignBitsInstruction
import all TlsAuthentication.Foundations.SignSynthesis

/-! # A complete adaptive signing player from individual bit decisions

Each half may use its own preliminary code. Every round can use a
different decision tree for each bit. The program, addresses and depths
are all fixed before enrollment and the signing tapes are sampled.
-/

namespace TlsAuthentication.Foundations.Signatures.Order.BitsTest
open Targets Circuit Authority.Lookup

open Online (Supported live needed)
variable {Ω S : Type} {d : Deployment Ω S} {plan : ServicePlan S} {en : Enrollment Ω}
  {q : Resources} {a : d.Attacker} {z : Advice d} {depth base width : Nat}

@[expose] public def Paid (l : Limits) (q : Resources) (depth base width : Nat) : Prop :=
  Fits q.endpoint 0 depth base ∧ Fits q.endpoint width depth base ∧
  l.rounds * price q.endpoint 0 depth base + price q.endpoint width depth base ≤ q.work

@[expose] public def LengthBound (d : Deployment Ω S) (plan : ServicePlan S)
    (q : Resources) (width : Nat) : Prop :=
  width ≤ 65535 ∧ ∀ (a : d.Attacker) (z : Advice d) (u : Supported d plan q a z),
    (needed a.val.length u).right.length ≤ width

public theorem wire_bound (env : Conditional.Environment d plan en q) :
    LengthBound d plan q 65535 :=
  ⟨Nat.le_refl _,fun _ _ u => (Online.terminal_size env u).2.2.2⟩

@[expose] public def Testable {A : Type} (depth base : Nat) (input : A → Bits)
    (cols : List (Bit A)) : Prop :=
  ∃ code : Code, code.length ≤ base ∧ Simple (fun u => gates (input u) code) cols depth

variable {A : Type}

@[expose] public def On (row : A → Supported d plan q a z) (depth base i w : Nat) :=
  let input := live i ∘ row
  Testable depth base input (left q (needed i ∘ row)) ∧
  Testable depth base input (right w (needed i ∘ row))

@[expose] public def Ready (d : Deployment Ω S) (plan : ServicePlan S)
    (q : Resources) (a : d.Attacker) (z : Advice d) (depth base i w : Nat) :=
  On (id : Supported d plan q a z → _) depth base i w

variable {row : A → Supported d plan q a z}

private theorem ask (env : Conditional.Environment d plan en q)
    {i w : Nat} (max : w ≤ 65535) (room : Fits q.endpoint w depth base)
    (ok : On row depth base i w)
    (size : ∀ u : Supported d plan q a z,
      (needed i u).tag < 8 ∧ (needed i u).index ≤ q.endpoint ∧
      (needed i u).left.length ≤ 146 ∧ (needed i u).right.length ≤ w) :
    ∃ op : Oracle.Instruction, op.size ≤ price q.endpoint w depth base ∧
      ∀ u, Oracle.eval op (live i (row u)) = needed i (row u) := by
  obtain ⟨⟨first,lf,a1⟩,⟨second,ls,a2⟩⟩ := ok
  have low := env.cost.traffic
  have enough := env.cost.size.network
  exact instruction (p := ⟨first,second,depth⟩) (q := q) (by omega) max room lf ls
    ⟨a1,a2⟩ (fun u => Online.live_size env i (row u)) (fun u => size (row u))

private theorem sumBound (xs : List Oracle.Instruction) (k : Nat)
    (h : ∀ op ∈ xs, op.size ≤ k) :
    (xs.map Oracle.Instruction.size).sum ≤ xs.length * k := by
  induction xs with
  | nil => simp
  | cons op xs ih =>
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,Nat.add_comm _ k]
    exact Nat.add_le_add (h _ List.mem_cons_self) (ih (fun _ m => h _ (List.mem_cons_of_mem _ m)))

public theorem program (env : Conditional.Environment d plan en q)
    (paid : Paid d.limits q depth base width)
    (small : LengthBound d plan q width)
    (asks : ∀ i, i < a.val.length → On row depth base i 0)
    (answer : On row depth base a.val.length width) :
    ∃ p : Oracle.Player,
      (p.queries.map Oracle.Instruction.size).sum + p.final.size ≤ q.work ∧
      p.queries.length = a.val.length ∧
      ∀ u i c, (p.queries ++ [p.final])[i]? = some c →
        Oracle.eval c (live i (row u)) = needed i (row u) := by
  have mk (i : Fin a.val.length) :
      ∃ op : Oracle.Instruction, op.size ≤ price q.endpoint 0 depth base ∧
        ∀ u, Oracle.eval op (live i.val (row u)) = needed i.val (row u) := by
    apply ask env (by decide) paid.1 (asks i i.isLt)
    intro u
    obtain ⟨tag,idx,body,empty⟩ := Online.question_size env i.isLt u
    exact ⟨tag,idx,body,by rw [empty]; exact Nat.le_refl _⟩
  obtain ⟨final,cost,out⟩ := ask env small.1 paid.2.1 answer (by
    intro u
    obtain ⟨tag,idx,body,_⟩ := Online.terminal_size env u
    exact ⟨tag,idx,body,small.2 a z u⟩)
  let qs := List.ofFn (fun i => (mk i).choose)
  have len : qs.length = a.val.length := List.length_ofFn
  refine ⟨⟨qs,final⟩,?_,len,?_⟩
  · have total := sumBound qs (price q.endpoint 0 depth base) (by
      intro op h
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp h
      exact (mk i).choose_spec.1)
    rw [len] at total
    exact Nat.le_trans (Nat.add_le_add (Nat.le_trans total
      (Nat.mul_le_mul_right _ a.property.1)) cost) paid.2.2
  intro sample i c found
  change (qs ++ [final])[i]? = some c at found
  by_cases hi : i < a.val.length
  · have h : i < qs.length := by omega
    rw [List.getElem?_append_left h,List.getElem?_eq_getElem h] at found
    obtain rfl := Option.some.inj found
    rw [show qs[i] = (mk ⟨i,hi⟩).choose from List.getElem_ofFn h]
    exact (mk ⟨i,hi⟩).choose_spec.2 sample
  have lt := (List.getElem?_eq_some_iff.mp found).choose
  rw [List.length_append,List.length_singleton] at lt
  have now : i = a.val.length := by omega
  rw [List.getElem?_append_right (by omega),len,now,Nat.sub_self] at found
  cases found
  rw [now]
  exact out sample

public theorem compile (env : Conditional.Environment d plan en q)
    (paid : Paid d.limits q depth base width)
    (small : LengthBound d plan q width)
    (asks : ∀ i, i < a.val.length → Ready d plan q a z depth base i 0)
    (answer : Ready d plan q a z depth base a.val.length width) :
    Compiled d plan q a z := by
  obtain ⟨p,cost,len,agree⟩ := program env paid small asks answer
  refine ⟨p,cost,len,?_⟩
  intro u hw hit x run i c found
  let row : Supported d plan q a z := ⟨u,hw,hit⟩
  have same : live i row = feed d plan a u x i := Synthesis.tape_eq i hit run
  rw [← same]
  change Oracle.eval c (live i row) = needed i row
  exact agree row i c found

end TlsAuthentication.Foundations.Signatures.Order.BitsTest
