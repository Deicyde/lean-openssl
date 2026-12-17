module

public import TlsAuthentication.Witness.Site

/-!
# Local operational correctness of the one-slot machine

A parser that selects a request must justify its specific flight, including
the key exchange, encoding, signature, protected records and private log.
Buffering, preservation, endpoint identity and single use are proved here.
-/
namespace TlsAuthentication.Witness.Site
open Targets Foundations Spec.TlsConn
attribute [local irreducible] law credential secret key publicKey

variable (issue : Issuer) (r : Responder)

/-- The only protocol-specific transition left to verify. Quantification is
over individual selected requests, independently of any client or relay. -/
@[expose] public def SelectedFlight : Prop :=
  ∀ (s : State) (slot : Service.Slot) (draft : Service.Draft),
    s.slot.consumed = false → slot.consumed = false →
    r.select (profile issue s.seed) slot = some draft →
    let out := r.respond (secret s.seed) s.coins.val slot draft
    (plan issue r).Send (server issue r) s 0 slot draft out.1 out.2

public theorem spent (s : State) (sid : Nat) (packet : Bytes)
    (closed : sid ≠ 0 ∨ s.slot.consumed = true) :
    (server issue r).receive s sid packet = (s, [], []) := by
  change receive issue r s sid packet = _
  rcases closed with h | h <;> simp [receive, h]

public theorem honest (selected : SelectedFlight issue r) :
    HonestServer (deployment issue r).game (plan issue r) where
  initial := by
    intro ω _
    refine ⟨rfl, ?_⟩
    intro id
    change (if id = 0 then (initial ω.1).slot else {}) = _
    simp [initial]
  credential := by
    intro s k sk hk
    exact credential_publicKey (seed := secret s.seed) (key := k) (sk := sk) hk
  transition := by
    intro s id packet next reply entries h
    change receive issue r s id packet = (next, reply, entries) at h
    change (plan issue r).Step (server issue r) s id packet next reply entries
    cases id with
    | succ id =>
      simp only [receive, Nat.succ_ne_zero, false_and, ↓reduceIte, Prod.mk.injEq] at h
      rw [ServicePlan.Step, ite_eq_right (by
        intro test
        have lt : id + 1 < 1 := test.1
        omega)]
      exact ⟨h.1.symm, h.2.1.symm, h.2.2.symm⟩
    | zero =>
      by_cases used : s.slot.consumed = false
      · rw [ServicePlan.Step, ite_eq_left (by exact ⟨Nat.zero_lt_succ _, used⟩)]
        let slot := {s.slot with pending := s.slot.pending ++ packet}
        cases hs : r.select (profile issue s.seed) slot with
        | none =>
          rw [receive, ite_eq_left ⟨rfl, used⟩] at h
          dsimp only at h
          rw [hs] at h
          simp only [Prod.mk.injEq] at h
          obtain ⟨rfl, rfl, rfl⟩ := h
          refine ⟨rfl, rfl, rfl, rfl, ?_, ?_⟩
          · intro j ne
            simp [plan, ne]
          · simp only [plan, ↓reduceIte]
            rw [hs]
            exact ⟨trivial, trivial, trivial⟩
        | some d =>
          have send := selected s slot d used used hs
          rw [receive, ite_eq_left ⟨rfl, used⟩] at h
          dsimp only at h
          rw [hs] at h
          simp only [Prod.mk.injEq] at h
          obtain ⟨rfl, rest⟩ := h
          refine ⟨rfl, rfl, rfl, rfl, ?_, ?_⟩
          · intro j ne
            simp [plan, ne]
          · rw [rest] at send
            simp only [plan, ↓reduceIte]
            rw [hs]
            exact ⟨trivial, send⟩
      · rw [receive, ite_eq_right (fun test => used test.2)] at h
        simp only [Prod.mk.injEq] at h
        rw [ServicePlan.Step, ite_eq_right (by exact fun test => used test.2)]
        exact ⟨h.1.symm, h.2.1.symm, h.2.2.symm⟩

end TlsAuthentication.Witness.Site
