module

public import TlsAuthentication.Foundations.SignGatesColumns
public import TlsAuthentication.Foundations.SignGatesMass
import all TlsAuthentication.Foundations.SignRunHead
import all TlsAuthentication.Foundations.SignObsFields
import all TlsAuthentication.Foundations.SignObsCompile
import all TlsAuthentication.Foundations.SignBitsFields
import all TlsAuthentication.Foundations.SignBitsLogic
import all TlsAuthentication.Foundations.SignBitsClamp
import all TlsAuthentication.Foundations.SignOnlineBill

/-! # Building the priced question and the two terminal halves -/

namespace TlsAuthentication.Foundations.Signatures.Order.Observed
open Targets Circuit Authority.Lookup BitsTest
open Authority.Machine (Components Responds compute_suffix gate_count_fee trim_prefix)
open Authority.Packet.Fragments (fee)
open Online (Supported live needed)

variable {Ω S A : Type} {d : Deployment Ω S} {plan : ServicePlan S} {en : Enrollment Ω}
  {q : Resources} {a : d.Attacker} {z : Advice d} {depth base i : Nat}
  {row : A → Supported d plan q a z} {codes : Components}

@[expose] public def measuredFront (n depth base : Nat) :=
  base + bill n (gatesFor depth * count n) (headCount n) + (4*n.log2 + 8)

@[expose] public def measuredBack (n depth base : Nat) :=
  base + bill n (gatesFor depth * (16 + 8 * 2048)) (tailCount 2048) + (4*n.log2 + 8)

@[expose] public def questionBill (n depth base : Nat) :=
  measuredFront n depth base + bill n 0 3

@[expose] public def answerBill (n depth base : Nat) :=
  measuredFront n depth base + measuredBack n depth base

@[expose] public def Priced (l : Limits) (q : Resources) (depth base : Nat) :=
  base + gatesFor depth * count q.endpoint ≤ q.endpoint*q.endpoint ∧
  base + gatesFor depth * (16 + 8 * 2048) ≤ q.endpoint*q.endpoint ∧
  l.rounds * questionBill q.endpoint depth base + answerBill q.endpoint depth base ≤ q.work

private theorem measured_front (env : Conditional.Environment d plan en q) (hi : i ≤ a.val.length)
    (space : base + gatesFor depth * count q.endpoint ≤ q.endpoint*q.endpoint)
    (head : MeasuredHead row i depth base) :
    ∃ r : Round, r.code.length ≤ q.endpoint*q.endpoint ∧
      (clip (cap q.endpoint) r).size ≤ measuredFront q.endpoint depth base ∧ ∀ u back, Source.Same (publicAt row u)
        (Oracle.eval ⟨r,back⟩ (live i (row u))) (needed i (row u)) := by
  obtain ⟨idx,key,c,lc,all⟩ := head
  obtain ⟨code,len,out⟩ := compute_suffix (input := live i ∘ row) c all
  have small (u : A) : (needed i (row u)).tag < 8 := by
    rcases Nat.lt_or_eq_of_le hi with lt | rfl
    · exact (Online.question_size env lt _).1
    exact (Online.terminal_size env _).1
  obtain ⟨r,e,size,ok⟩ := read (src := live i ∘ row) out key small
    (fun u => Online.format_needed env hi (row u)) (fun u => has_body env hi (row u))
  rw [columns_length] at len
  have small := gate_count_fee c
  have fits : r.code.length ≤ q.endpoint*q.endpoint := by
    rw [e,List.length_append]
    omega
  refine ⟨r,fits,?_,ok⟩
  have bill := trim_prefix (low env.cost) e len size fits
  exact Nat.le_trans bill (Nat.add_le_add_right (Nat.add_le_add_right lc _) _)

public theorem measured_ask (env : Conditional.Environment d plan en q)
    (paid : Priced d.limits q depth base) (hi : i < a.val.length)
    (head : MeasuredHead row i depth base) : Asked row i (questionBill q.endpoint depth base) := by
  obtain ⟨r,len,sz,ok⟩ := measured_front env (Nat.le_of_lt hi) paid.1 head
  let op : Oracle.Instruction := ⟨r,Online.blank⟩
  refine ⟨trimmed q.endpoint op,Nat.add_le_add sz
    (trim_size (r := Online.blank) (low env.cost) (Nat.le_refl 0) (Nat.le_refl 3)),?_⟩
  intro u
  rw [trim_eval (m := op) (Online.live_size env i (row u)) len (Nat.zero_le _)]
  exact ok u _

public theorem measured_answer (env : Conditional.Environment d plan en q)
    (paid : Priced d.limits q depth base) (head : MeasuredHead row a.val.length depth base)
    (body : Measured (live a.val.length ∘ row) (right 2048 (needed a.val.length ∘ row)) depth base) :
    Answered row (answerBill q.endpoint depth base) := by
  obtain ⟨r,len,sz,ok⟩ := measured_front env (Nat.le_refl _) paid.1 head
  obtain ⟨c,hc,simple⟩ := body
  obtain ⟨code,lc,all⟩ := compute_suffix (input := live a.val.length ∘ row) c simple
  obtain ⟨s,eq,fs,sig⟩ := tail_round (input := live a.val.length ∘ row) all
    (fun u => Online.terminal_signature_length env (row u)) (by decide)
  rw [right,bytes_length] at lc
  have back : s.code.length ≤ q.endpoint*q.endpoint := by
    rw [eq,List.length_append]
    have size := gate_count_fee c
    have space := paid.2.1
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

public theorem price_calibrated :
    Priced Calibration.network Calibration.resources 29 (677*2^40) := by
  unfold Priced
  decide +kernel

end TlsAuthentication.Foundations.Signatures.Order.Observed
