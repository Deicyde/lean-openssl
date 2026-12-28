module

public import TlsAuthentication.Foundations.ShareCasesNegotiated
public import TlsAuthentication.Foundations.CompiledPolicy
import all TlsAuthentication.Foundations.SessionUnion
import all TlsAuthentication.Foundations.Channel

/-!
# Separating negotiated mismatch from the key distribution switch

For a successful exchange, each channel only spends the distinguishing
part of the game's budget. The failure term is reserved for the joint
estimate over all possible positions in the effective client offer.
-/

namespace TlsAuthentication.Foundations.Origins.ShareCases
open Targets Composition Spec.TlsConn Channel

variable {Ξ : Type} {law : Law Ξ} {q : Resources} {e : Advantages}
  {tests slots : Nat} {f g : Rat} {P : Ξ → Prop}

@[expose] public def AfterExchange (b : Origins.Branch law q) (tests : Nat) : Prop :=
  (∀ x, law.support x → b.extracted true x → b.expanded false x) ∧
  ∃ T : Nat → Ξ → Prop,
    (∀ x, law.support x → b.expanded true x → ∃ j, j < 2 * tests ∧ T j x) ∧
    ∀ j, j < 2 * tests → ∃ terminal : Terminal law q, terminal.Covers (T j)

public theorem distinguish (b : Origins.Branch law q) (later : AfterExchange b tests)
    (game : ExtractedKey (q.limits 0) f g)
    (schedule : KeyScheduleSecurity (q.limits 16) e.schedule)
    (finished : FinishedSecurity (q.limits 1) e.finished)
    (record : RecordSecurity q.records e.record) :
    law.probability (b.extracted false) ≤ g + e.schedule +
      (2 * (tests : Rat)) * (e.finished + e.record) := by
  obtain ⟨next,T,last,terminals⟩ := later
  have gap := (game b.suite b.offered b.group b.supported law _ b.exchange.uniform).2
  have step := b.exchange.gap (fun p => exchangeGuess b.suite b.group p false)
    (fun p => exchangeGuess b.suite b.group p true) gap
  have kdf := b.expand.gap (fun p => expandGuess b.suite p false)
    (fun p => expandGuess b.suite p true)
    (schedule.2 b.suite b.offered law _ b.expand.uniform)
  refine channel_union law (b.extracted false) (fun _ => False)
    (b.extracted false) (b.extracted true) (b.expanded false) (b.expanded true)
    T { e with exchange := g } tests 0 g (fun _ _ => Or.inr) next last
    (by rw [law.probability_false]; exact Rat.le_refl) step.1 (by rw [Rat.zero_add]; exact Rat.le_refl) kdf.1 ?_
  intro j hj
  obtain ⟨terminal,proof⟩ := terminals j hj
  exact terminal.bound (e := e) proof finished record

/-- Each channel challenge is chosen on the original common probability
space. Only its extraction event may cover a hit at this stage. -/
@[expose] public def SuccessfulCases (law : Law Ξ) (q : Resources) (slots tests : Nat)
    (P : Ξ → Prop) : Prop :=
  ∃ H C : Nat → Ξ → Prop,
    (∀ x, law.support x → P x →
      (∃ i, i < 2 ∧ H i x) ∨ (∃ i, i < 12 * slots * (q.shares + 1) ∧ C i x)) ∧
    (∀ i, i < 2 → HashCase law q (H i)) ∧
    ∀ i, i < 12 * slots * (q.shares + 1) →
      ∃ b : Origins.Branch law q, (∀ x, law.support x → C i x → b.extracted false x) ∧
        AfterExchange b tests

public theorem successful_bound (sim : SuccessfulCases law q slots tests P)
    (hash : TranscriptHashSecurity (q.limits 1) e.hash)
    (game : ExtractedKey (q.limits 0) f g)
    (schedule : KeyScheduleSecurity (q.limits 16) e.schedule)
    (finished : FinishedSecurity (q.limits 1) e.finished)
    (record : RecordSecurity q.records e.record) :
    law.probability P + e.generator ≤ sessionCost {e with exchange := g} slots q.shares tests := by
  obtain ⟨H,C,cover,hashes,channels⟩ := sim
  refine session_union law P H C {e with exchange := g} slots q.shares tests cover
    (fun i hi => hash_case_bound (e := e) (hashes i hi) hash) ?_
  intro i hi
  obtain ⟨b,hit,later⟩ := channels i hi
  exact Rat.le_trans (Origins.event_le law hit)
    (distinguish (e := e) b later game schedule finished record)

end TlsAuthentication.Foundations.Origins.ShareCases
