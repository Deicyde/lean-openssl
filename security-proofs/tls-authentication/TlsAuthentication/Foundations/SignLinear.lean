module

public import TlsAuthentication.Foundations.SignLinearBound

/-!
# Mixed signing simulation with shared passive replay

The unchanged player budget pays for one recomputation of a passive
prefix and for the terminal pair of output circuits. The proof below
discharges every slot up to and including the chosen round. A later
slot keeps its original online circuit. Only those remaining slots and
the final output need independent semantic proofs to obtain coverage.
-/

namespace TlsAuthentication.Foundations.Signatures.Order.Linear
open Targets Targets.Recorder Circuit Composition Experiment Spec.TlsConn Source

variable {S Ω : Type} {d : Deployment Ω S} {plan : ServicePlan S} {en : Enrollment Ω}
  {q : Resources} {a : d.Attacker} {z : Advice d} {width i j : Nat} {r s : Round} {l : Limits}

public theorem after (f : Online.Schedule l q) (op : Oracle.Instruction) {rs : Program}
    (later : i < j) (round : rs[j]? = some s) :
    (player i op rs f).queries[j]? = some ((f.ask j).query s) := by
  obtain ⟨pos,rfl⟩ := List.getElem?_eq_some_iff.mp round
  simp only [player]
  rw [List.getElem?_append_right (by rw [List.length_replicate]; omega),
    List.length_replicate,show j-i = j-(i+1)+1 by omega,List.getElem?_cons_succ]
  rw [List.getElem?_eq_getElem (by rw [Online.query_length,List.length_drop]; omega)]
  simp only [Online.queries,List.getElem_map,List.getElem_zipIdx,List.getElem_drop,
    show i+1+(j-(i+1)) = j by omega]

public theorem mixed (env : Conditional.Environment d plan en q)
    (h : Family d plan q a z i r width) (round : a.val[i]? = some r)
    (budget : Fits q a.val i (charge q (min width q.endpoint) (a.val.take i) r))
    (f : Online.Schedule d.limits q) :
    ∃ op : Oracle.Instruction,
      op.first.code.length ≤ 4*size a.val+1 ∧
      op.size ≤ charge q (min width q.endpoint) (a.val.take i) r ∧
      let p := player i op a.val f
      Oracle.Eligible (q.limits d.limits.rounds) p ∧
      p.queries.length = a.val.length ∧
      ∀ u : RowAt d plan q a z, ∀ j, j ≤ i → ∀ c, p.queries[j]? = some c →
        Same (d.publicInput u.val.1) (Oracle.eval c (feed d plan a u.val.1 u.val.2 j))
          (atRound d plan a z u.val.1 u.val.2 j) := by
  have pos := (List.getElem?_eq_some_iff.mp round).choose
  obtain ⟨op,len,paid,ok⟩ := (h.clip env.cost).realize env round
  have gates := Nat.le_trans len (Nat.succ_le_succ (network round))
  exact ⟨op,gates,paid,eligible env.cost a pos op paid budget f,depth op f pos,
    fun u _ le => replay h env round f op ok u le⟩

public theorem covers (env : Conditional.Environment d plan en q)
    (h : Family d plan q a z i r width) (round : a.val[i]? = some r)
    (budget : Fits q a.val i (charge q (min width q.endpoint) (a.val.take i) r))
    (f : Online.Schedule d.limits q)
    (other : ∀ u : RowAt d plan q a z, ∀ j, i < j → ∀ s, a.val[j]? = some s →
      Same (d.publicInput u.val.1)
        (Oracle.eval ((f.ask j).query s) (feed d plan a u.val.1 u.val.2 j))
        (atRound d plan a z u.val.1 u.val.2 j))
    (last : ∀ u : RowAt d plan q a z,
      let m := Oracle.eval ⟨f.left.result,f.right.result⟩
        (feed d plan a u.val.1 u.val.2 a.val.length)
      let n := atRound d plan a z u.val.1 u.val.2 a.val.length
      let p := d.publicInput u.val.1
      m.tag = n.tag ∧ keyAt p m.index = keyAt p n.index ∧
        m.left = n.left ∧ m.right = n.right) :
    Covers d plan en q (instrument Recorder.actual) a z := by
  obtain ⟨op,_,_,paid,len,ok⟩ := mixed env h round budget f
  refine Source.play env (player i op a.val f) paid len ?_ ?_
  · intro ω hw hit x done j c present
    let u : RowAt d plan q a z := ⟨(ω,x),hw,hit,done⟩
    rcases Nat.lt_or_ge i j with later | le
    · have pos := (List.getElem?_eq_some_iff.mp present).choose
      rw [len] at pos
      have cur := List.getElem?_eq_getElem pos
      rw [after f op later cur] at present
      cases present
      exact other u j later _ cur
    exact ok u j le c present
  exact fun ω hw hit x done => last ⟨(ω,x),hw,hit,done⟩

end TlsAuthentication.Foundations.Signatures.Order.Linear
