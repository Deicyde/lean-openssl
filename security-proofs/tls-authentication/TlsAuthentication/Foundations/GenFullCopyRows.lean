module

public import TlsAuthentication.Foundations.GenFullCopyCore
import all TlsAuthentication.Foundations.DrawReplay
import all TlsAuthentication.Foundations.AnnotateClock
import all TlsAuthentication.Foundations.SeenHost
import all TlsAuthentication.Targets.Client
import all tls.Random
import all HostComp

/-!
# Reindexing the served receipts

Before the first host request, both random-byte offsets are zero.
Copy that request at the new part using only the host bytes it reads.
The remaining draws are pure, so subsequent row changes may reset the
two counters independently.
-/

namespace TlsAuthentication.Foundations.Generator.Machine
open Targets Recorder.Progress Spec.TlsConn

variable {Ω S : Type} {d : Deployment Ω S} {u v : Ω} {post : Rng → Nat → Prop}
  {g h : Rng} {rs target : List Receipt} {part used here spent : Nat}

attribute [local irreducible] Rng.draw

@[expose] public def RowAgree (d : Deployment Ω S) (u v : Ω) (g : Rng)
    (rs target : List Receipt) : Prop :=
  let env := Env.mk d.address (d.publicInput u).epoch
  let i := firstUse env g rs
  let k := firstUse env g target
  0 < i → i ≤ d.limits.rounds → 0 < k →
    ∀ j, j < d.limits.bytesPerPart → d.host u i .randomByte j = d.host v k .randomByte j

private def resetAt (i part used : Nat) : Recorder.Count :=
  fun op => if op = .randomByte then (if i = part then used else 0) else 0

private theorem reset_zero (i part : Nat) : resetAt i part 0 = fun _ => 0 := by
  funext op
  simp only [resetAt,ite_self]

private theorem head_match {x y : Receipt} (same : x.event = y.event) :
    y = {x with part := y.part} := by
  rcases x with ⟨i,src,n,bs⟩
  rcases y with ⟨k,src',n',bs'⟩
  have pair := congrArg (fun a => replies [a]) same
  change [((src,n),bs)] = [((src',n'),bs')] at pair
  cases pair
  rfl

private theorem serve_again
    (step : CopyStep ⟨d.address,(d.publicInput u).epoch⟩ post)
    (epoch : (d.publicInput u).epoch = (d.publicInput v).epoch)
    (full : Populated g) (served : Served d u g part used rs h)
    (short : rs.length ≤ 2048) (width : ∀ x ∈ rs, 0 < x.count ∧ x.count < 2^16)
    (same : rs.map Receipt.event = target.map Receipt.event)
    (order : CopyOrder d.limits.rounds here target)
    (fits : spent ≤ d.limits.bytesPerPart)
    (ready : post g rs.length ∨ used = 0 ∧ spent = 0 ∧ RowAgree d u v g rs target) :
    Served d v g here spent target h := by
  induction served generalizing target here spent with
  | nil =>
    cases target with
    | nil => exact .nil
    | cons => cases same
  | @ask g next last part used x xs m pos asc lim draw room more ih =>
    cases order with
    | nil => cases same
    | @cons _ y ys positive ordered bound tail =>
      obtain ⟨head,sameTail⟩ := List.cons.inj same
      obtain ⟨k,src,n,bs⟩ := y
      have matchHead := head_match head
      change (⟨k,src,n,bs⟩ : Receipt) = {x with part := k} at matchHead
      cases matchHead
      let y : Receipt := {x with part := k}
      let env := Env.mk d.address (d.publicInput u).epoch
      change (g.draw env x.source x.count).run.runFrom (d.host u x.part)
        (resetAt x.part part used) = (some (x.answer,next),m) at draw
      have small : xs.length ≤ 2048 := Nat.le_trans (Nat.le_succ _) short
      have nextFull := populated_draw full draw
      have nextWidth := fun z (hz : z ∈ xs) => width z (List.mem_cons_of_mem x hz)
      have casesDraw := step full (width x List.mem_cons_self) small draw
      by_cases quiet : (g.draw env x.source x.count).run = .pure (some (x.answer,next))
      · let r := resetAt k here spent
        have tight : r .randomByte ≤ d.limits.bytesPerPart := by
          simp only [r,resetAt,↓reduceIte]
          split <;> omega
        refine Served.ask (x := y) (next := next) (m := r) positive ordered bound ?_ tight ?_
        · rw [← epoch]
          change (g.draw env x.source x.count).run.runFrom _ _ = _
          rw [quiet,Spec.HostComp.runFrom]
          rfl
        refine ih nextFull small nextWidth sameTail tail tight ?_
        rcases ready with late | ⟨rfl,rfl,agree⟩
        · exact .inl (casesDraw.elim (fun ok => ok.2 late) (fun ok => ok.2))
        rw [reset_zero,quiet,Spec.HostComp.runFrom] at draw
        have zero : m .randomByte = 0 := congrFun (Prod.mk.inj draw).2.symm _
        refine .inr ⟨zero,by unfold r; rw [reset_zero],?_⟩
        change RowAgree d u v g (x :: xs) (y :: ys) at agree
        unfold RowAgree at agree
        dsimp only at agree
        rw [firstUse_cons_quiet (x := x) quiet,firstUse_cons_quiet (x := y) quiet] at agree
        exact agree
      obtain ⟨before,after⟩ := casesDraw.resolve_left (fun ok => quiet ok.1)
      obtain ⟨rfl,rfl,agree⟩ := ready.resolve_left before
      rw [reset_zero] at draw
      have nonzero : m .randomByte ≠ 0 := fun eq => quiet (draw_pure draw eq)
      change RowAgree d u v g (x :: xs) (y :: ys) at agree
      unfold RowAgree at agree
      dsimp only at agree
      rw [firstUse_cons_active (x := x) draw nonzero,firstUse_cons_active (x := y) draw nonzero]
        at agree
      refine Served.ask (x := y) (next := next) (m := m) positive ordered bound ?_ room
        (ih nextFull small nextWidth sameTail tail room (.inl after))
      rw [← epoch]
      change (g.draw env x.source x.count).run.runFrom (d.host v k) (resetAt k here 0) = _
      rw [reset_zero]
      apply ReplayHost.random_congr draw
      · have clock := ReplayHost.only_clock (Recorder.draw_bytes env g x.source x.count)
          (d.host u x.part) (fun _ => 0)
        rw [draw] at clock
        exact clock
      exact fun j hj => agree pos lim positive j (Nat.lt_of_lt_of_le hj room)

public theorem copy_rows (step : CopyStep ⟨d.address,(d.publicInput u).epoch⟩ post)
    (full : Populated g) (served : Served d u g 0 0 rs h)
    (epoch : (d.publicInput u).epoch = (d.publicInput v).epoch)
    (short : rs.length ≤ 2048) (width : ∀ x ∈ rs, 0 < x.count ∧ x.count < 2^16)
    (same : rs.map Receipt.event = target.map Receipt.event)
    (order : CopyOrder d.limits.rounds 0 target)
    (agree : RowAgree d u v g rs target) :
    Served d v g 0 0 target h :=
  serve_again step epoch full served short width same order (Nat.zero_le _) (.inr ⟨rfl,rfl,agree⟩)

end TlsAuthentication.Foundations.Generator.Machine
