module

public import TlsAuthentication.Foundations.SignGatesResidual
import all TlsAuthentication.Foundations.SignGatesCompile
import all TlsAuthentication.Foundations.SignOnline
import all TlsAuthentication.Foundations.SignSynthesisRound
import all TlsAuthentication.Foundations.SignSource
import all TlsAuthentication.Foundations.SignRunHead
import all TlsAuthentication.Foundations.SignObsFields
import all TlsAuthentication.Foundations.SignObsCompile
import all TlsAuthentication.Foundations.SignBitsFields
import all TlsAuthentication.Foundations.SignBitsLogic
import all TlsAuthentication.Foundations.SignBitsClamp
import all TlsAuthentication.Foundations.SignOnlineBill

/-!
# Pricing each signing query at its own network round

The list of actual rounds determines the total instruction charge.
A round may use its own circuit bound, while the terminal instruction
has a separate budget for both halves of its answer.
-/

namespace TlsAuthentication.Foundations.Signatures.Order.Observed
open Targets Circuit Experiment Targets.Recorder Authority.Lookup BitsTest
open Authority.Machine (Components Responds compute_suffix gate_count_fee trim_prefix)
open Authority.Packet.Fragments (fee)
open Online (Supported live needed)

variable {Ω S A : Type} {d : Deployment Ω S} {plan : ServicePlan S} {en : Enrollment Ω}
  {q : Resources} {a : d.Attacker} {z : Advice d} {depth base i : Nat}
  {row : A → Supported d plan q a z}

public theorem stage_ask (env : Conditional.Environment d plan en q)
    (space : base + gatesFor depth * count q.endpoint ≤ q.endpoint*q.endpoint)
    (hi : i < a.val.length)
    (head : MeasuredHead row i depth base) : Asked row i (questionBill q.endpoint depth base) := by
  obtain ⟨r,len,sz,ok⟩ := measured_front env (Nat.le_of_lt hi) space head
  let op : Oracle.Instruction := ⟨r,Online.blank⟩
  refine ⟨trimmed q.endpoint op,Nat.add_le_add sz
    (trim_size (r := Online.blank) (low env.cost) (Nat.le_refl 0) (Nat.le_refl 3)),?_⟩
  intro u
  rw [trim_eval (m := op) (Online.live_size env i (row u)) len (Nat.zero_le _)]
  exact ok u _

public theorem stage_answer (env : Conditional.Environment d plan en q)
    (space : base + gatesFor depth * count q.endpoint ≤ q.endpoint*q.endpoint)
    (backSpace : base + gatesFor depth * (16 + 8 * 2048) ≤ q.endpoint*q.endpoint)
    (head : MeasuredHead row a.val.length depth base)
    (body : Measured (live a.val.length ∘ row) (right 2048 (needed a.val.length ∘ row)) depth base) :
    Answered row (answerBill q.endpoint depth base) := by
  obtain ⟨r,len,sz,ok⟩ := measured_front env (Nat.le_refl _) space head
  obtain ⟨c,hc,simple⟩ := body
  obtain ⟨code,lc,all⟩ := compute_suffix (input := live a.val.length ∘ row) c simple
  obtain ⟨s,eq,fs,sig⟩ := tail_round (input := live a.val.length ∘ row) all
    (fun u => Online.terminal_signature_length env (row u)) (by decide)
  rw [right,bytes_length] at lc
  have back : s.code.length ≤ q.endpoint*q.endpoint := by
    rw [eq,List.length_append]
    have size := gate_count_fee c
    omega
  have bill := trim_prefix (low env.cost) eq lc fs back
  let op : Oracle.Instruction := ⟨r,s⟩
  refine ⟨trimmed q.endpoint op,Nat.add_le_add sz (Nat.le_trans bill ?_),?_⟩
  · unfold measuredBack
    omega
  intro u
  dsimp only
  rw [trim_eval (m := op) (Online.live_size env _ (row u)) len back]
  obtain ⟨tag,h⟩ := ok u s
  obtain ⟨active,sign⟩ := (terminal_body env (row u)).1
  obtain ⟨index,msg⟩ := h.resolve_left active
  exact ⟨tag,index,msg.resolve_left sign,sig u⟩

private theorem prices (ops : List Oracle.Instruction) (rs : List Round) (k : Round → Nat)
    (len : ops.length = rs.length)
    (bound : ∀ i (hi : i < ops.length) (hr : i < rs.length), ops[i].size ≤ k rs[i]) :
    (ops.map Oracle.Instruction.size).sum ≤ (rs.map k).sum := by
  induction ops generalizing rs with
  | nil => simp
  | cons op more ih =>
    cases rs with
    | nil => contradiction
    | cons r rest =>
      rw [List.map_cons,List.map_cons,List.sum_cons,List.sum_cons]
      exact Nat.add_le_add (bound 0 (Nat.zero_lt_succ _) (Nat.zero_lt_succ _))
        (ih rest (Nat.succ.inj len) fun i hi hr =>
          bound (i+1) (Nat.succ_lt_succ hi) (Nat.succ_lt_succ hr))

public theorem stage_player (_env : Conditional.Environment d plan en q)
    {k : Round → Nat} {l : Nat} (bill : (a.val.map k).sum + l ≤ q.work)
    (asks : ∀ i r, a.val[i]? = some r → Asked row i (k r))
    (last : Answered row l) :
    ∃ p : Oracle.Player, Oracle.Eligible (q.limits d.limits.rounds) p ∧
      p.queries.length = a.val.length ∧
      (∀ u i c, p.queries[i]? = some c → Source.Same (publicAt row u)
        (Oracle.eval c (live i (row u))) (needed i (row u))) ∧
      (∀ u, let out := Oracle.eval p.final (live a.val.length (row u))
            let goal := needed a.val.length (row u)
            out.tag = goal.tag ∧ Source.keyAt (publicAt row u) out.index =
              Source.keyAt (publicAt row u) goal.index ∧ out.left = goal.left ∧
              out.right = goal.right) := by
  obtain ⟨final,fee,answer⟩ := last
  let mk := fun i : Fin a.val.length =>
    asks i.val a.val[i.val] (List.getElem?_eq_getElem i.isLt)
  let qs := List.ofFn (fun i => (mk i).choose)
  have len : qs.length = a.val.length := List.length_ofFn
  refine ⟨⟨qs,final⟩,⟨Nat.le_trans (Nat.le_of_eq len) a.property.1,?_⟩,len,?_,answer⟩
  · have total : (qs.map Oracle.Instruction.size).sum ≤ (a.val.map k).sum := by
      apply prices qs a.val k len
      intro j hj bound
      rw [show qs[j] = (mk ⟨j,bound⟩).choose from List.getElem_ofFn hj]
      exact (mk ⟨j,bound⟩).choose_spec.1
    exact Nat.le_trans (Nat.add_le_add total fee) bill
  intro u i c found
  change qs[i]? = some c at found
  obtain ⟨hi,rfl⟩ := List.getElem?_eq_some_iff.mp found
  have pos : i < a.val.length := len ▸ hi
  rw [show qs[i] = (mk ⟨i,pos⟩).choose from List.getElem_ofFn hi]
  exact (mk ⟨i,pos⟩).choose_spec.2 u

public theorem stage_covers (env : Conditional.Environment d plan en q)
    {k : Round → Nat} {l : Nat} (bill : (a.val.map k).sum + l ≤ q.work)
    (asks : ∀ i r, a.val[i]? = some r → Asked (id : Supported d plan q a z → _) i (k r))
    (last : Answered (id : Supported d plan q a z → _) l) :
    Covers d plan en q (instrument actual) a z := by
  obtain ⟨p,price,len,questions,out⟩ := stage_player env bill asks last
  apply Source.play env p price len
  · intro ω hw hit x run i c found
    have same := questions ⟨ω,hw,hit⟩ i c found
    simp only [id_eq,needed,live,Synthesis.tape_eq i hit run] at same
    exact same
  intro ω hw hit x run
  have same := out ⟨ω,hw,hit⟩
  simp only [id_eq,needed,live,Synthesis.tape_eq _ hit run] at same
  exact same

end TlsAuthentication.Foundations.Signatures.Order.Observed
