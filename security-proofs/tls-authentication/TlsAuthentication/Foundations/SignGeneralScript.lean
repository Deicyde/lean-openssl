module

public import TlsAuthentication.Foundations.SignGeneralQuestion

/-!
# Actual requests and replies, in order

Every script action accounts for exactly one instruction, using the
game's no-op on client and non-signing service calls. The proof handles
both silent signing failures and disclosures, and ends before following
a continuation after the accepting reply.
-/

namespace TlsAuthentication.Foundations.Signatures.Order
open Targets Experiment Service Circuit Spec.TlsConn
open scoped Classical

variable {Ω S : Type} {d : Deployment Ω S} {plan : ServicePlan S}
  {en : Enrollment Ω} {q : Resources} {ω : Ω} {s mid : S} {i : Nat} {h : History}
  {coins : Nat → Bytes}

public abbrev Row := Oracle.Move × Bits
@[expose] public def skip : Row := (idle,[false])

@[expose] public noncomputable def disclose (p : PublicInput) (key : Key)
    (secret : Option Bytes) : Row :=
  let move : Oracle.Move := if ∃ g ∈ p.directory, g.key = key then
    ⟨6,handle p key,[],[]⟩ else idle
  (move,match secret with | none => [false] | some sk => true :: octets sk)

@[expose] public noncomputable def rows (srv : Server S) (plan : ServicePlan S) :
    Script → S → List (Call × Result) → List Row
  | .stop, _, _ => []
  | .client _ _, _, [] => []
  | .client cmd next, s, (call,r) :: tail =>
    if call ≠ cmd.call ∨ (call,r) = (Call.connect,Result.ret 1) then [skip]
    else skip :: rows srv plan (next r) s tail
  | .corrupt key next, s, log =>
    disclose (plan.profile s) key (srv.credential s key) ::
      rows srv plan (next ((srv.credential s key).getD [])) s log
  | .server id packet next, s, log =>
    let (s',reply,entries) := srv.receive s id packet
    (question srv plan s id packet,response entries) :: rows srv plan (next reply) s' log

/-- The table here is the chronological sequence of oracle moves on a
single path. It is never supplied as advice to a circuit. -/
public inductive ValidRows (srv : Server S) (s : S) (p : PublicInput) (h : History)
    (coins : Nat → Bytes) (slots : Nat) : Nat → List Row → Prop where
  | nil {i : Nat} : ValidRows srv s p h coins slots i []
  | cons {i j : Nat} {row : Row} {rest}
      (reply : Answer srv s p h coins slots i row.1 j row.2)
      (more : ValidRows srv s p h coins slots j rest) :
      ValidRows srv s p h coins slots i (row :: rest)

private theorem reveal (reg : Registered d en) (hw : d.law.support ω)
    {key : Key} {n : Nat} (logged : Entry.corrupt key ∈ h) :
    let row := disclose (d.publicInput ω) key (d.server.credential (d.initial ω) key)
    Answer d.server (d.initial ω) (d.publicInput ω) h coins n i row.1 i row.2 := by
  dsimp only [disclose]
  by_cases yes : ∃ g ∈ (d.publicInput ω).directory, g.key = key
  · obtain ⟨grant,lookup,eq⟩ := handle_ok yes
    obtain ⟨sk,cred,_⟩ := reg.ownership ω hw grant (List.mem_of_getElem? lookup)
    rw [eq] at cred
    rw [ite_eq_left yes,cred]
    exact .reveal grant sk lookup (eq.symm ▸ cred) rfl (eq.symm ▸ logged)
  · have absent : d.server.credential (d.initial ω) key = none := by
      cases h : d.server.credential (d.initial ω) key with
      | none => rfl
      | some secret => exact (yes ((reg.handles ω hw).2 _ _ h)).elim
    rw [ite_eq_right yes,absent]
    exact .idle rfl

private def Aligned (coins : Nat → Bytes) (slots i : Nat) (xs : ReadLog) : Prop :=
  i + xs.length ≤ slots ∧ ∀ j x, xs[j]? = some x → coins (i+j) = x.2

private theorem Aligned.cons {x : Nat × Bytes} {xs : ReadLog} {slots : Nat}
    (fit : Aligned coins slots i (x :: xs)) :
    i < slots ∧ coins i = x.2 ∧ Aligned coins slots (i+1) xs := by
  obtain ⟨len,agree⟩ := fit
  rw [List.length_cons] at len
  refine ⟨by omega,agree 0 x rfl,by omega,?_⟩
  intro j y found
  rw [show i+1+j = i+(j+1) by omega]
  exact agree (j+1) y found

private theorem script_rows (env : Conditional.Environment d plan en q)
    (hw : d.law.support ω) (script : Script) (log : List (Call × Result))
    (profile : plan.profile s = d.publicInput ω)
    (cred : d.server.credential s = d.server.credential (d.initial ω))
    (logged : history d.server script s log ⊆ h)
    (fit : Aligned coins plan.slots i (reads d.server plan script s log)) :
    ValidRows d.server (d.initial ω) (d.publicInput ω) h coins plan.slots i
      (rows d.server plan script s log) := by
  induction script generalizing s i log with
  | stop => exact .nil
  | client cmd next ih =>
    cases log with
    | nil => exact .nil
    | cons x tail =>
      obtain ⟨call,r⟩ := x
      rw [rows]
      split
      · exact .cons (.idle rfl) .nil
      · rename_i pass
        obtain ⟨same,active⟩ := not_or.mp pass
        rw [history,ite_eq_right same,ite_eq_right active] at logged
        rw [reads,ite_eq_right pass] at fit
        exact .cons (.idle rfl) (ih r tail profile cred
          (fun _ hx => logged (List.mem_cons_of_mem _ hx)) fit)
  | corrupt key next ih =>
    rw [history] at logged
    rw [rows]
    refine .cons (j := i) ?_ (ih _ log profile cred (fun _ hx =>
      logged (List.mem_cons_of_mem _ hx)) fit)
    rw [profile,cred]
    exact reveal env.registry hw (logged List.mem_cons_self)
  | server id packet next ih =>
    obtain ⟨mid,reply,entries,step⟩ :
        ∃ s' r e, d.server.receive s id packet = (s',r,e) := ⟨_,_,_,rfl⟩
    have act := env.server.transition _ _ _ _ _ _ step
    have saved : plan.profile mid = plan.profile s ∧
        d.server.credential mid = d.server.credential s := by
      unfold ServicePlan.Step at act
      split at act
      · exact ⟨act.1,act.2.1⟩
      · rw [act.1]; exact ⟨rfl,rfl⟩
    rw [history,step] at logged
    dsimp only at logged
    have inLog : entries ⊆ h := by
      intro e mem
      exact logged (List.mem_append_left _
        (List.mem_append_left _ (List.mem_append_right _ mem)))
    have tail : history d.server (next reply) mid log ⊆ h :=
      fun _ hx => logged (List.mem_append_right _ hx)
    rw [reads,step] at fit
    rw [rows,step]
    dsimp only at fit ⊢
    have run := fun j => ih reply (i := j) log (saved.1.trans profile) (saved.2.trans cred) tail
    split at fit
    · rename_i read
      obtain ⟨within,tape,again⟩ := fit.cons
      exact .cons (asked env.registry hw profile cred act inLog read within tape) (run _ again)
    · rename_i none
      have empty := idle_response act none
      have silent : question d.server plan s id packet = idle := by
        rw [question,ite_eq_right none]
      rw [silent,empty]
      exact .cons (.idle rfl) (run _ fit)

@[expose] public noncomputable def actualRows (d : Deployment Ω S) (plan : ServicePlan S)
    (a : d.Attacker) (ω : Ω) (x : Observation) :=
  rows d.server plan (d.game.script a ω) (d.initial ω) x.log

public theorem actual_valid (env : Conditional.Environment d plan en q)
    {a : d.Attacker} {z : Advice d} {x : Observation}
    (hw : d.law.support ω) (fixed : advice d plan ω = z)
    (run : Composition.execute (spec d.address) (d.game.sample a ω).input = .done x)
    (ok : (Call.connect,Result.ret 1) ∈ x.log) :
    ValidRows d.server (d.initial ω) (d.publicInput ω) (d.game.log a ω x)
      (fun j => (ordered d plan en a z ω)[j]?.getD []) plan.slots 0
      (actualRows d plan a ω x) := by
  obtain ⟨tail,eq⟩ := ordered_prefix env hw fixed run ok
  have size := ((scheduledOrder plan.slots en.signWidth (order d plan en a z (en.seed ω))).keeps _
    (signing_blocks env.coins ω hw)).1
  change (ordered d plan en a z ω).length = plan.slots at size
  rw [← eq,List.length_append,List.length_map] at size
  refine script_rows env hw (d.game.script a ω) x.log (env.server.initial ω hw).1 rfl
    (fun _ m => m) ?_
  change Aligned _ _ 0 (requested d plan a ω x)
  refine ⟨by omega,?_⟩
  intro j row found
  have hj : j < (requested d plan a ω x).length := List.getElem?_eq_some_iff.mp found |>.choose
  rw [Nat.zero_add,← eq]
  dsimp only
  rw [List.getElem?_append_left (by simpa only [List.length_map] using hj),
    List.getElem?_map,found]
  rfl

end TlsAuthentication.Foundations.Signatures.Order
