module

public import TlsAuthentication.Foundations.ShareExactChallenge
public import TlsAuthentication.Foundations.ShareCasesChannels
import all TlsAuthentication.Foundations.Channel
import all tls.KeySchedule

/-!
# Switching the extracted key on successful exchanges

The response to failure is identical in both games. Cancel its probability
exactly, even for a player that answers yes on failure. This leaves the
actual success transcript and the independent schedule digest on the same
sample space, paying only the distinguishing part of the exchange budget.
-/
namespace TlsAuthentication.Foundations.Origins.ShareExact
open Targets Composition Spec.TlsConn Spec.Tlsext Spec.Tls13 Channel SessionProduct
attribute [local irreducible] exchange

variable {Ω S : Type} {d : Deployment Ω S} {plan : ServicePlan S} {en : Enrollment Ω}
  {q : Resources} {n i off : Nat} {s : Suite} {g : NamedGroup} {f δ : Rat}

@[expose] public def extracted (s : Suite) (raw : Bytes) : Bytes :=
  (handshakeSecret s (earlySecret s (zeroString s)) raw).toList

@[expose] public def accepts (p : Oracle.Player) (client server key : Bytes) : Prop :=
  Oracle.guess (Oracle.eval p.final
    ([true] ++ Circuit.octets client ++ Circuit.octets server ++ Circuit.octets key))

@[expose] public def Success (plan : ServicePlan S) (en : Enrollment Ω)
    (i off : Nat) (s : Suite) (g : NamedGroup) (choose : Advice d → EligiblePlayer (q.limits 0))
    (ideal : Bool) (x : Draw Ω) : Prop :=
  ∃ client server raw, exchange g (input d i off g x) = some (client,server,raw) ∧
    accepts (choose (advice d plan en i off s g x)).val client server
      (if ideal then (reserve x).take s.hash.L else extracted s raw)

private theorem empty (p : EligiblePlayer (q.limits 0)) : p.val.queries = [] :=
  List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero p.property.1)

private theorem answer (p : EligiblePlayer (q.limits 0)) (msg : Circuit.Bits) :
    (Oracle.run p.val msg (fun _ _ => ((),[])) ()).2 = Oracle.eval p.val.final msg := by
  rw [Oracle.run, empty p]
  rfl

private theorem parts (coins : IndependentCoins d plan en)
    (width : 32 ≤ q.draws) (lt : i < plan.slots) (fit : off + clientWidth g ≤ q.draws)
    (room : s.hash.L ≤ n) (choose : Advice d → EligiblePlayer (q.limits 0))
    (ideal : Bool) {x : Draw Ω} (hx : (law d.law q n).support x) :
    (challenge coins width lt fit room choose).event
      (fun p => exchangeGuess s g p ideal) x ↔
    match exchange g (input d i off g x) with
    | none => Oracle.guess (Oracle.eval (choose (advice d plan en i off s g x)).val.final [false])
    | some (client,server,raw) => accepts (choose (advice d plan en i off s g x)).val
        client server (if ideal then (reserve x).take s.hash.L else extracted s raw) := by
  obtain ⟨head,tail,who⟩ := challenge_parts coins width lt fit room choose hx
  unfold Oracle.Challenge.event exchangeGuess
  dsimp only
  rw [head,tail,who,answer]
  cases exchange g (input d i off g x) with
  | none => rfl
  | some result => obtain ⟨client,server,raw⟩ := result; rfl

public theorem success_event (coins : IndependentCoins d plan en)
    (width : 32 ≤ q.draws) (lt : i < plan.slots) (fit : off + clientWidth g ≤ q.draws)
    (room : s.hash.L ≤ n) (choose : Advice d → EligiblePlayer (q.limits 0))
    (ideal : Bool) {x : Draw Ω} (hx : (law d.law q n).support x) :
    Success plan en i off s g choose ideal x ↔
      exchange g (input d i off g x) ≠ none ∧
      (challenge coins width lt fit room choose).event (fun p => exchangeGuess s g p ideal) x := by
  rw [parts coins width lt fit room choose ideal hx]
  unfold Success
  cases exchange g (input d i off g x) with
  | none => simp
  | some result =>
    obtain ⟨client,server,raw⟩ := result
    simp [and_assoc]

private theorem separate (coins : IndependentCoins d plan en)
    (width : 32 ≤ q.draws) (lt : i < plan.slots) (fit : off + clientWidth g ≤ q.draws)
    (room : s.hash.L ≤ n) (choose : Advice d → EligiblePlayer (q.limits 0))
    (ideal : Bool) :
    let w := law d.law q n
    w.probability ((challenge coins width lt fit room choose).event
      (fun p => exchangeGuess s g p ideal)) =
    w.probability (Success plan en i off s g choose ideal) +
    w.probability (fun x => exchange g (input d i off g x) = none ∧
      Oracle.guess (Oracle.eval (choose (advice d plan en i off s g x)).val.final [false])) := by
  dsimp only
  rw [Law.probability_split _ _ (fun x => exchange g (input d i off g x) ≠ none)]
  congr 1
  · exact Law.probability_congr _ fun _ hx =>
      (success_event coins width lt fit room choose ideal hx).symm
  · apply Law.probability_congr
    intro x hx
    rw [parts coins width lt fit room choose ideal hx]
    cases exchange g (input d i off g x) <;> simp

private theorem cancel {a b c t : Rat} (h : a + t ≤ b + t + c) : a ≤ b + c := by
  rw [Rat.add_assoc b, Rat.add_comm t c, ← Rat.add_assoc] at h
  exact Rat.add_le_add_right.mp h

public theorem success_gap (coins : IndependentCoins d plan en)
    (width : 32 ≤ q.draws) (lt : i < plan.slots) (fit : off + clientWidth g ≤ q.draws)
    (room : s.hash.L ≤ n) (choose : Advice d → EligiblePlayer (q.limits 0))
    (offer : Offered s) (supported : g ∈ supportedGroups)
    (game : ExtractedKey (q.limits 0) f δ) :
    Oracle.Gap ((law d.law q n).probability (Success plan en i off s g choose false))
      ((law d.law q n).probability (Success plan en i off s g choose true)) δ := by
  let ch := challenge coins width lt fit room choose
  have gap := ch.gap (fun p => exchangeGuess s g p false) (fun p => exchangeGuess s g p true)
    (game s offer g supported _ _ ch.uniform).2
  unfold ch at gap
  rw [separate, separate] at gap
  exact ⟨cancel gap.1,cancel gap.2⟩

end TlsAuthentication.Foundations.Origins.ShareExact
