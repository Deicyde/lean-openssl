module

public import TlsAuthentication.Foundations.SignServiceIndex
import all TlsAuthentication.Foundations.SignServiceIndex
import all TlsAuthentication.Foundations.SignServiceTrace
import all TlsAuthentication.Foundations.Service
import all TlsAuthentication.Targets.Game
import all TlsAuthentication.Targets.Adversary
import all tls.Wire

/-!
# The executable service move at every observed request

The only advice is the fixed ephemeral tape. In particular, the key
directory can vary with enrollment. The interpreter sees the public input
of this run and computes handles by DER lookup without private advice.
-/

namespace TlsAuthentication.Foundations.Signatures.Order.ServiceRun
open Targets Experiment Service Spec.TlsConn Source

variable {Ω S A : Type} {g : Game Ω S A} {d : Deployment Ω S} {plan : ServicePlan S}
  {en : Enrollment Ω} {ω : Ω} {srv : Server S} {p : PublicInput}

/-- Compiled input form, with an ordinary byte string of ephemeral
advice. Neither the number nor the order of consumed signing blocks
is an input. -/
@[expose] public def interpret (plan : ServicePlan S) (p : PublicInput) (tape : Bytes)
    (packets : List Request) : List Oracle.Move :=
  replay plan p (indices p) (chunk tape) (fun _ => {}) packets

private theorem exact_service (honest : HonestServer g plan) (program : Script)
    (st : S) (log : List (Call × Result)) {tapes : Nat → Bytes}
    (publicEq : plan.profile st = p) (pub : Published p)
    (fixed : ∀ i, i < plan.slots → tapes i = g.server.ephemeral st i) :
    let service := serviceRows g.server plan program st log
    let moves := replay plan p (indices p) tapes (plan.slot st) (service.map Prod.fst)
    ∀ (j : Nat) (row : Request × Row), service[j]? = some row →
      ∃ move, moves[j]? = some move ∧ Same p move row.2.1 := by
  induction program generalizing st log with
  | stop => simp [serviceRows]
  | corrupt key next ih => exact ih _ _ _ publicEq fixed
  | client cmd next ih =>
    cases log with
    | nil => simp [serviceRows]
    | cons pair tail =>
      obtain ⟨call,r⟩ := pair
      rw [serviceRows]
      split
      · simp
      · exact ih _ _ _ publicEq fixed
  | server i packet next ih =>
    obtain ⟨mid,reply,h,eq⟩ :
        ∃ mid reply h, g.server.receive st i packet = (mid,reply,h) := ⟨_,_,_,rfl⟩
    have step := honest.transition _ _ _ _ _ _ eq
    obtain ⟨profile,eph,slots⟩ := persistent step
    have tail := ih reply mid log (profile.trans publicEq) (by rw [eph]; exact fixed)
    have ok := checked_step step (publicEq.symm ▸ pub) (fixed i)
    rw [publicEq] at ok
    rw [serviceRows,eq]
    dsimp only
    rw [List.map_cons,replay]
    cases result : advance plan p (indices p) i (tapes i) (plan.slot st i) packet with
    | mk after move =>
      rw [result] at ok
      obtain ⟨slot,moveEq⟩ := ok
      change after = _ at slot
      dsimp only
      rw [slot,slots]
      intro j row found
      cases j with
      | zero => cases found; exact ⟨move,rfl,moveEq⟩
      | succ j => exact tail j row found

public theorem actual_service (honest : HonestServer d.game plan) (pub : d.game.Published)
    (coins : IndependentCoins d plan en) (hw : d.law.support ω)
    (a : d.Attacker) (v : Observation) :
    let service := serviceRows d.server plan (d.game.script a ω) (d.initial ω) v.log
    let p := d.publicInput ω
    let tape := ephemeralTape d plan ω
    ∀ (j : Nat) (row : Request × Row), service[j]? = some row →
      ∃ move, (interpret plan p tape ((service.take (j+1)).map Prod.fst))[j]? = some move ∧
        Same p move row.2.1 ∧
        ∀ (coins : Nat → Bytes) state,
          Signatures.query d.server (d.initial ω) p coins plan.slots state move =
            Signatures.query d.server (d.initial ω) p coins plan.slots state row.2.1 := by
  obtain ⟨profile,start⟩ := honest.initial ω hw
  have full := exact_service honest (d.game.script a ω) (d.game.initial ω) v.log
    profile (pub ω hw).1 (fun _ hi => chunk_eq coins hw hi)
  rw [funext start] at full
  intro service p tape j row found
  obtain ⟨move,atIndex,same⟩ := full j row found
  refine ⟨move,?_,same,fun _ _ => same.query _ _ _ _ _⟩
  have take (xs : List Request) (slots : Nat → Slot) (n : Nat) :
      replay plan p (indices p) (chunk tape) slots (xs.take n) =
      (replay plan p (indices p) (chunk tape) slots xs).take n := by
    induction xs generalizing n slots with
    | nil => simp [replay]
    | cons pair tail ih =>
      obtain ⟨i,bs⟩ := pair
      cases n with
      | zero => rfl
      | succ n =>
        rw [List.take_succ_cons,replay,replay]
        cases advance plan p (indices p) i (chunk tape i) (slots i) bs
        exact congrArg (List.cons _) (ih _ _)
  rw [interpret,List.map_take,take,List.getElem?_take_of_lt (Nat.lt_succ_self _)]
  exact atIndex

end TlsAuthentication.Foundations.Signatures.Order.ServiceRun
