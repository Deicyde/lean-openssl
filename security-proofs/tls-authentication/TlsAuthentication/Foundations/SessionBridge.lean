module

public import TlsAuthentication.Foundations.SessionBridgePacket
public import TlsAuthentication.Foundations.SessionBridgeFinish
public import TlsAuthentication.Foundations.SessionProductChannel

/-!
# Paying for a terminal check with two independently compiled players

Use a charged privacy player with a final candidate in its payload wires
and a one-query Finished player. The integrity player is generated from
the privacy player. The remaining verification step concerns the original
TLS opening and Finished equations and freshness of copied outputs.
-/

namespace TlsAuthentication.Foundations.Origins.SessionBridge
open Targets Composition Oracle Channel Spec.Tls13

variable {Ω : Type} {d : Law Ω} {q : Resources} {e : Advantages}

/-- Only these two player families need to be supplied. -/
public structure Players (d : Law Ω) (q : Resources) where
  suite : Suite
  offered : Offered suite
  privacy : Challenge d q.records (suite.keyLen + suite.ivLen)
  finish : Challenge d (q.limits 1) suite.hash.L

namespace Players

@[expose] public def terminal (a : Players d q) : Terminal d q where
  suite := a.suite
  offered := a.offered
  privacy := a.privacy
  integrity := integrityChallenge a.privacy
  finish := a.finish

/-- The record and Finished keys come from adjacent fixed intervals.
The two compilers can see their own complementary data. -/
@[expose] public def fromReserve (base : Law Ω) (q : Resources) (n : Nat)
    (s : Suite) (offer : Offered s) (offset : Nat)
    (fit : offset + SessionProduct.blockWidth s ≤ n)
    (privacy : SessionProduct.Compiler Ω q.records)
    (finish : SessionProduct.Compiler Ω (q.limits 1)) :
    Players (SessionProduct.law base q n) q :=
  let t := SessionProduct.terminal base q n s offer offset fit privacy privacy finish
  ⟨s, offer, t.privacy, t.finish⟩

/-- The three original game tapes at a handshake response. -/
public theorem reserve_tapes (base : Law Ω) (q : Resources) (n : Nat)
    (s : Suite) (offer : Offered s) (offset : Nat)
    (fit : offset + SessionProduct.blockWidth s ≤ n)
    (privacy : SessionProduct.Compiler Ω q.records)
    (finish : SessionProduct.Compiler Ω (q.limits 1)) (x : SessionProduct.Draw Ω) :
    let t := (fromReserve base q n s offer offset fit privacy finish).terminal
    t.privacy.tape x = SessionProduct.slice offset (SessionProduct.keyWidth s) x ∧
    t.integrity.tape x = t.privacy.tape x ∧
    t.privacy.tape x ++ t.finish.tape x = SessionProduct.slice offset (SessionProduct.blockWidth s) x :=
  SessionProduct.terminal_tapes base q n s offer offset fit privacy privacy finish x

/-- A positive ideal test must expose fresh evidence. Replaying an issued
ciphertext under its original sequence number is explicitly excluded. -/
@[expose] public def Evidence (a : Players d q) (x : Ω) : Prop :=
  (WellPaired a.suite (a.privacy.player x).val (a.privacy.tape x) ∧
    FreshOpening a.suite (a.privacy.player x).val (a.privacy.tape x)) ∨
  FreshFinished a.suite (a.finish.player x).val (a.finish.tape x)

public theorem verified (a : Players d q) (x : Ω) (hit : a.Evidence x) :
    a.terminal.integrity.event (recordForgery a.terminal.suite) x ∨
    a.terminal.finish.event (tagForgery a.terminal.suite) x := by
  rcases hit with ⟨good, opened⟩ | finish
  · exact Or.inl (record_event good opened)
  · exact Or.inr (finish_event (q := q) (a.finish.player x).property finish)

public theorem covers (a : Players d q) {P : Ω → Prop}
    (real : ∀ x, d.support x → P x →
      a.privacy.event (fun p => recordGuess a.suite p false) x)
    (ideal : ∀ x, d.support x →
      a.privacy.event (fun p => recordGuess a.suite p true) x → a.Evidence x) :
    a.terminal.Covers P :=
  ⟨real, fun x hx hit => a.verified x (ideal x hx hit)⟩

/-- Use exactly the original record privacy/integrity budget and the
one-query Finished game, without an additional loss for moving the queries. -/
public theorem bound (a : Players d q) {P : Ω → Prop}
    (real : ∀ x, d.support x → P x →
      a.privacy.event (fun p => recordGuess a.suite p false) x)
    (ideal : ∀ x, d.support x →
      a.privacy.event (fun p => recordGuess a.suite p true) x → a.Evidence x)
    (finished : FinishedSecurity (q.limits 1) e.finished)
    (record : RecordSecurity q.records e.record) :
    d.probability P ≤ e.finished + e.record :=
  a.terminal.bound (e := e) (a.covers real ideal) finished record

end Players

/-- Supply the terminal verification field of the session program using
the transformed player on every test, before the experiment is sampled. -/
@[expose] public def channels {tests : Nat} (b : Branch d q)
    (a : Fin (2 * tests) → Players d q)
    (extract : ∀ x, d.support x → b.extracted true x → b.expanded false x)
    (expansion : ∀ x, d.support x → b.expanded true x →
      ∃ j, (a j).privacy.event (fun p => recordGuess (a j).suite p false) x)
    (verify : ∀ j x, d.support x →
      (a j).privacy.event (fun p => recordGuess (a j).suite p true) x → (a j).Evidence x) :
    SessionProduct.ChannelPrograms d q tests where
  branch := b
  terminal := fun j => (a j).terminal
  key := extract
  application := expansion
  verification := fun j x hx hit => (a j).verified x (verify j x hx hit)

end TlsAuthentication.Foundations.Origins.SessionBridge
