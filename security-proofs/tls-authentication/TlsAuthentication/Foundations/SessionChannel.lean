module

public import TlsAuthentication.Foundations.SessionTerminal
public import TlsAuthentication.Foundations.SessionUnion

/-!
# Accounting for one guessed channel

Each implication relates actual outputs of the two adjacent games on
supported samples. Each game has its own uniform tape. No uniformity is
assumed for the tape selected by a successful handshake.
-/

namespace TlsAuthentication.Foundations.Origins
open Targets Composition Spec.TlsConn Spec.Tlsext

variable {Ω : Type} {law : Law Ω} {q : Resources} {e : Advantages}

public structure Branch (law : Law Ω) (q : Resources) where
  suite : Spec.Tls13.Suite
  offered : Channel.Offered suite
  group : NamedGroup
  supported : group ∈ supportedGroups
  exchange : Oracle.Challenge law (q.limits 0)
    (Channel.clientWidth group + Channel.serverWidth group + suite.hash.L)
  expand : Oracle.Challenge law (q.limits 16)
    (suite.hash.L + 16 * (suite.keyLen + suite.ivLen + suite.hash.L))

namespace Branch
variable (b : Branch law q)

@[expose] public def failure (ω : Ω) : Prop :=
  Channel.exchange b.group ((b.exchange.tape ω).take
    (Channel.clientWidth b.group + Channel.serverWidth b.group)) = none

@[expose] public def extracted (ideal : Bool) : Ω → Prop :=
  b.exchange.event fun p => Channel.exchangeGuess b.suite b.group p ideal

@[expose] public def expanded (ideal : Bool) : Ω → Prop :=
  b.expand.event fun p => Channel.expandGuess b.suite p ideal

/-- A pointwise simulation at both transitions, followed by one terminal
case per direction and verification attempt. -/
@[expose] public def Covers (P : Ω → Prop) (tests : Nat) : Prop :=
  (∀ ω, law.support ω → P ω → b.failure ω ∨ b.extracted false ω) ∧
  (∀ ω, law.support ω → b.extracted true ω → b.expanded false ω) ∧
  ∃ T : Nat → Ω → Prop,
    (∀ ω, law.support ω → b.expanded true ω → ∃ j, j < 2 * tests ∧ T j ω) ∧
    ∀ j, j < 2 * tests → ∃ terminal : Terminal law q, terminal.Covers (T j)

public theorem bound {P : Ω → Prop} {tests : Nat} (covers : b.Covers P tests)
    (exchange : KeyExchangeSecurity (q.limits 0) e.exchange)
    (schedule : KeyScheduleSecurity (q.limits 16) e.schedule)
    (finished : FinishedSecurity (q.limits 1) e.finished)
    (record : RecordSecurity q.records e.record) :
    law.probability P ≤ e.exchange + e.schedule + (2 * (tests : Rat)) * (e.finished + e.record) := by
  obtain ⟨start, next, T, last, terminals⟩ := covers
  obtain ⟨fail, dist, _, _, price, key⟩ := exchange
  obtain ⟨bad, gap⟩ := key b.suite b.offered b.group b.supported law _ b.exchange.uniform
  have step := b.exchange.gap (fun p => Channel.exchangeGuess b.suite b.group p false)
    (fun p => Channel.exchangeGuess b.suite b.group p true) gap
  have kdf := b.expand.gap (fun p => Channel.expandGuess b.suite p false)
    (fun p => Channel.expandGuess b.suite p true)
    (schedule.2 b.suite b.offered law _ b.expand.uniform)
  refine channel_union law P b.failure (b.extracted false) (b.extracted true)
    (b.expanded false) (b.expanded true) T e tests fail dist start next last
    bad step.1 price kdf.1 ?_
  intro j hj
  obtain ⟨terminal, proof⟩ := terminals j hj
  exact terminal.bound (e := e) proof finished record

end Branch
end TlsAuthentication.Foundations.Origins
