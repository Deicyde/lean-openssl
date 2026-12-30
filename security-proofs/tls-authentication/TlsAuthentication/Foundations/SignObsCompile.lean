module

public import TlsAuthentication.Foundations.SignObsPrice

/-! # Building the actual charged instructions

A chosen position can change across executions and use any alias.
The compiled program itself has to be the same across all of them.
The back half is blank except for the terminal answer.
-/

namespace TlsAuthentication.Foundations.Signatures.Order.Observed
open Targets Circuit Authority.Lookup BitsTest
open Online (Supported live needed)

variable {Ω S : Type} {d : Deployment Ω S} {plan : ServicePlan S} {en : Enrollment Ω}
  {q : Resources} {a : d.Attacker} {z : Advice d} {depth base width : Nat}

variable {A : Type} {src : A → Bits} {m : A → Oracle.Move} {idx : A → Nat} {code : Code}

variable {row : A → Supported d plan q a z} {i : Nat}
open Composition Experiment Targets.Recorder

@[expose] public def publicAt (row : A → Supported d plan q a z) (u : A) :=
  d.publicInput (row u).val

@[expose] public def Head (row : A → Supported d plan q a z) (i depth base : Nat) :=
  ∃ idx, Resolves (publicAt row) q (needed i ∘ row) idx ∧
    Testable depth base (live i ∘ row) (columns q (needed i ∘ row) idx)

@[expose] public def Body (row : A → Supported d plan q a z) (depth base : Nat) :=
  Testable depth base (live a.val.length ∘ row) (right 2048 (needed a.val.length ∘ row))

@[expose] public def Asked (row : A → Supported d plan q a z) (i k : Nat) :=
  ∃ op : Oracle.Instruction, op.size ≤ k ∧ ∀ u, Source.Same (publicAt row u)
    (Oracle.eval op (live i (row u))) (needed i (row u))

@[expose] public def Answered (row : A → Supported d plan q a z) (k : Nat) :=
  ∃ op : Oracle.Instruction, op.size ≤ k ∧ ∀ u,
    let out := Oracle.eval op (live a.val.length (row u))
    let goal := needed a.val.length (row u)
    out.tag = goal.tag ∧ Source.keyAt (publicAt row u) out.index =
      Source.keyAt (publicAt row u) goal.index ∧ out.left = goal.left ∧ out.right = goal.right

private theorem front (env : Conditional.Environment d plan en q) (hi : i ≤ a.val.length)
    (head : Head row i depth base) :
    ∃ r : Round, r.code.length ≤ frontGates q.endpoint depth base ∧
      fields r ≤ headCount q.endpoint ∧ ∀ u back, Source.Same (publicAt row u)
        (Oracle.eval ⟨r,back⟩ (live i (row u))) (needed i (row u)) := by
  obtain ⟨idx,key,c,lc,all⟩ := head
  obtain ⟨code,len,out⟩ := compute (input := live i ∘ row) c all
  have small (u : A) : (needed i (row u)).tag < 8 := by
    rcases Nat.lt_or_eq_of_le hi with lt | rfl
    · exact (Online.question_size env lt _).1
    exact (Online.terminal_size env _).1
  obtain ⟨r,e,size,ok⟩ := read (src := live i ∘ row) out key small
    (fun u => Online.format_needed env hi (row u)) (fun u => has_body env hi (row u))
  refine ⟨r,?_,size,ok⟩
  rw [e]
  rw [columns_length] at len
  exact Nat.le_trans len (Nat.add_le_add_right lc _)

private theorem low (cost : Adequate d plan en q) : 2^24 ≤ q.endpoint := by
  have := cost.traffic
  have := cost.size.network
  omega

public theorem ask (env : Conditional.Environment d plan en q)
    (cap : Funded d.limits q depth base) (hi : i < a.val.length)
    (head : Head row i depth base) : Asked row i (askBill q.endpoint depth base) := by
  obtain ⟨r,len,sz,ok⟩ := front env (Nat.le_of_lt hi) head
  let op : Oracle.Instruction := ⟨r,Online.blank⟩
  have enough := low env.cost
  refine ⟨trimmed q.endpoint op,Nat.add_le_add (trim_size enough len sz)
    (trim_size (r := Online.blank) enough (Nat.le_refl 0) (Nat.le_refl 3)),?_⟩
  intro u
  rw [trim_eval (m := op) (Online.live_size env i (row u)) (Nat.le_trans len cap.1)
    (Nat.zero_le _)]
  exact ok u _

public theorem answer (env : Conditional.Environment d plan en q)
    (cap : Funded d.limits q depth base) (head : Head row a.val.length depth base)
    (body : Body row depth base) : Answered row (lastBill q.endpoint depth base) := by
  obtain ⟨r,len,sz,ok⟩ := front env (Nat.le_refl _) head
  obtain ⟨c,hc,simple⟩ := body
  obtain ⟨code,lc,all⟩ := compute (input := live a.val.length ∘ row) c simple
  obtain ⟨s,eq,fs,sig⟩ := tail_round (input := live a.val.length ∘ row) all
    (fun u => Online.terminal_signature_length env (row u)) (by decide)
  have back : s.code.length ≤ backCost 2048 depth base := by
    rw [eq]
    rw [right,bytes_length] at lc
    exact Nat.le_trans lc (Nat.add_le_add_right hc _)
  let op : Oracle.Instruction := ⟨r,s⟩
  have enough := low env.cost
  refine ⟨trimmed q.endpoint op,Nat.add_le_add (trim_size enough len sz)
    (trim_size enough back fs),?_⟩
  intro u
  dsimp only
  rw [trim_eval (m := op) (Online.live_size env _ (row u)) (Nat.le_trans len cap.1)
    (Nat.le_trans back cap.2.1)]
  obtain ⟨tag,h⟩ := ok u s
  obtain ⟨active,sign⟩ := (terminal_body env (row u)).1
  obtain ⟨index,msg⟩ := h.resolve_left active
  exact ⟨tag,index,msg.resolve_left sign,sig u⟩

end TlsAuthentication.Foundations.Signatures.Order.Observed
