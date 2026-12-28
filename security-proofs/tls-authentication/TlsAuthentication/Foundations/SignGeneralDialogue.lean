module

public import TlsAuthentication.Foundations.SignGeneralScript

/-!
# From emitted instructions to the signature game

The scheduler, coin alignment, successful and failed oracle replies,
and mirror of the actual log follow from the original deployment.
The only circuit-level checks below evaluate the submitted instructions
against public inputs and preceding replies, then read the final payload.
-/

namespace TlsAuthentication.Foundations.Signatures.Order
open Targets Composition Experiment Circuit Spec.TlsConn

variable {Ω S : Type} {d : Deployment Ω S} {plan : ServicePlan S}
  {en : Enrollment Ω} {q : Resources} {ω : Ω} {s : S} {i : Nat} {h : History}
  {coins : Nat → Bytes} {slots : Nat} {p : PublicInput} {srv : Server S}

public theorem count (srv : Server S) (plan : ServicePlan S) (script : Script)
    (s : S) (log : List (Call × Result)) (n : Nat) (bound : Within n script) :
    (rows srv plan script s log).length ≤ n := by
  induction script generalizing n s log with
  | stop => exact Nat.zero_le _
  | client cmd next ih =>
    cases n with
    | zero => contradiction
    | succ n =>
      cases log with
      | nil => exact Nat.zero_le _
      | cons pair tail =>
        obtain ⟨call,r⟩ := pair
        rw [rows]
        split
        · exact Nat.succ_le_succ (Nat.zero_le _)
        · exact Nat.succ_le_succ (ih r _ _ n (bound r))
  | corrupt key next ih =>
    cases n with
    | zero => contradiction
    | succ n =>
      rw [rows]
      exact Nat.succ_le_succ (ih _ _ _ n (bound _))
  | server id packet next ih =>
    cases n with
    | zero => contradiction
    | succ n =>
      rw [rows]
      exact Nat.succ_le_succ (ih _ _ _ n (bound _))

public theorem pad {rs : List Row} (ok : ValidRows srv s p h coins slots i rs)
    (n : Nat) : ValidRows srv s p h coins slots i (rs ++ List.replicate n skip) := by
  induction ok with
  | nil =>
    rw [List.nil_append]
    induction n with
    | zero => exact .nil
    | succ n ih =>
      rw [List.replicate_succ]
      exact .cons (.idle rfl) ih
  | cons step _ ih => exact .cons step ih

/-- A fixed number of query slots, even when the API returns early. -/
@[expose] public noncomputable def calls (d : Deployment Ω S) (plan : ServicePlan S)
    (a : d.Attacker) (ω : Ω) (x : Observation) : List Row :=
  let tr := actualRows d plan a ω x
  tr ++ List.replicate (a.val.length - tr.length) skip

public theorem calls_length (a : d.Attacker) (ω : Ω) (x : Observation) :
    (calls d plan a ω x).length = a.val.length := by
  have within : Within a.val.length (d.game.script a ω) :=
    run_within (d.publicInput ω) a.val _ (Nat.le_refl _)
  have length : (actualRows d plan a ω x).length ≤ a.val.length :=
    count d.server plan (d.game.script a ω) _ _ _ within
  unfold calls
  rw [List.length_append,List.length_replicate]
  omega

/-- Evaluation against precisely the preceding public replies. -/
public inductive Follows : Bits → List Oracle.Instruction → List Row → Bits → Prop where
  | nil {past} : Follows past [] [] past
  | cons {past : Bits} {u : Oracle.Instruction} {row : Row}
      {us : List Oracle.Instruction} {rs : List Row} {last : Bits}
      (eval : Oracle.eval u past = row.1)
      (more : Follows (past ++ row.2) us rs last) :
      Follows past (u :: us) (row :: rs) last

public theorem Follows.length {past last : Bits} {us : List Oracle.Instruction} {rs : List Row}
    (ok : Follows past us rs last) : us.length = rs.length := by
  induction ok with
  | nil => rfl
  | cons _ _ ih => exact congrArg Nat.succ ih

public theorem Follows.dialogue {past last : Bits} {us : List Oracle.Instruction} {rs : List Row}
    (ok : Follows past us rs last) (valid : ValidRows srv s p h coins slots i rs) :
    Dialogue srv s p h coins slots i past us last := by
  induction ok generalizing i with
  | nil => exact .nil _ _
  | cons eval _ ih =>
    cases valid with
    | cons reply more =>
      exact .cons (by rw [eval]; exact reply) (ih more)

public theorem checked (env : Conditional.Environment d plan en q)
    {a : d.Attacker} {z : Advice d} {x : Observation} {us : List Oracle.Instruction}
    {last : Bits} (hw : d.law.support ω) (fixed : advice d plan ω = z)
    (run : execute (spec d.address) (d.game.sample a ω).input = .done x)
    (ok : (Call.connect,Result.ret 1) ∈ x.log)
    (follows : Follows (initialBits (d.publicInput ω)) us (calls d plan a ω x) last) :
    us.length ≤ d.limits.rounds ∧
      Dialogue d.server (d.initial ω) (d.publicInput ω) (d.game.log a ω x)
        (fun j => (ordered d plan en a z ω)[j]?.getD []) plan.slots 0
        (initialBits (d.publicInput ω)) us last := by
  refine ⟨?_,follows.dialogue (pad (actual_valid env hw fixed run ok) _)⟩
  rw [follows.length,calls_length]
  exact a.property.1

/-- No simulator or work bound is inferred from the environment here.
Given the charged code, the script and payload checks suffice for every
cell of the original selective reduction. -/
public theorem covers (env : Conditional.Environment d plan en q)
    {a : d.Attacker} {z : Advice d} {r : Recorder} (player : Oracle.Player)
    (work : (player.queries.map Oracle.Instruction.size).sum + player.final.size ≤ q.work)
    (shape : player.queries.length = a.val.length)
    (wires : ∀ ω, d.law.support ω → Cell d plan r q a z ω →
      ∀ v, execute (spec d.address) (d.game.sample a ω).input = .done v →
      ∀ last t b w, Captured r d.address (d.game.sample a ω) v last t b w →
        (d.publicInput ω).Allows (d.publicInput ω).cfg.host w.key →
        ¬ Prior (d.game.log a ω v) w →
        ∃ out, Follows (initialBits (d.publicInput ω)) player.queries (calls d plan a ω v) out ∧
          Copies (d.publicInput ω) w (Oracle.eval player.final out)) :
    Covers d plan en q r a z := by
  refine ⟨fun seed => scheduledOrder _ _ (order d plan en a z seed),player,
    ⟨Nat.le_trans (Nat.le_of_eq shape) a.property.1,work⟩,?_⟩
  intro ω hw hit
  obtain ⟨v,run,yes,fresh,last,t,b,w,cap,allowed,new⟩ := hit.2.2
  obtain ⟨out,follow,copy⟩ := wires ω hw hit v run last t b w cap allowed new
  exact dialogue_win env hw cap fresh allowed new (checked env hw hit.1 run yes follow).2 copy

end TlsAuthentication.Foundations.Signatures.Order
