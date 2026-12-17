module

public import tls.ClientComp
import all tls.ClientComp

/-!
# Successful paths through the TLS handshake program

A trace is proof data, including private action replies. It is never exported to the peer.
The two trace arguments of `Runs` are the input and the unused suffix. This makes sequencing
explicit and lets us refer to the exact messages consumed by different checks.
-/

namespace TlsAuthentication

open Spec.TlsConn Spec.Tlsext

public inductive Step where
  | incoming (message : Incoming)
  | action (op : ClientAction) (reply : op.Result)

public abbrev Trace := List Step

/-- Big-step paths of the actual client program. Every action reply is allowed. A receive
must get one of its requested types. Neither an abort nor a loop has a successful path. -/
public inductive Runs {α : Type} : ClientComp α → Trace → α → Trace → Prop where
  | done {a : α} {t} : Runs (.pure a) t a t
  | recv {types next t a u} (m : Incoming) (ok : m.msg_type ∈ types)
      (rest : Runs (next m) t a u) :
      Runs (.awaitMessage types next) (.incoming m :: t) a u
  | act {op : ClientAction} {next t a u} (r : op.Result)
      (rest : Runs (next r) t a u) :
      Runs (.action op next) (.action op r :: t) a u

namespace Runs

variable {α β : Type} {p : ClientComp α} {f : α → ClientComp β}
  {xs ys : Trace} {a : α} {b : β}

public theorem suffix (h : Runs p xs a ys) : ∃ pre, xs = pre ++ ys := by
  induction h with
  | done => exact ⟨[], rfl⟩
  | recv m _ _ ih =>
    obtain ⟨pre, rfl⟩ := ih
    exact ⟨.incoming m :: pre, rfl⟩
  | @act op _ _ _ _ r _ ih =>
    obtain ⟨pre, rfl⟩ := ih
    exact ⟨.action op r :: pre, rfl⟩

public theorem bind_iff : Runs (p >>= f) xs b ys ↔
    ∃ a mid, Runs p xs a mid ∧ Runs (f a) mid b ys := by
  change Runs (ClientComp.bind p f) xs b ys ↔ _
  constructor
  · induction p generalizing xs with
    | pure x => exact fun h => ⟨x, xs, .done, h⟩
    | abort | loops => intro h; cases h
    | awaitMessage types next ih =>
      intro h
      cases h with
      | recv m ok rest =>
        obtain ⟨x, mid, h₁, h₂⟩ := ih m rest
        exact ⟨x, mid, .recv m ok h₁, h₂⟩
    | action op next ih =>
      intro h
      cases h with
      | act r rest =>
        obtain ⟨x, mid, h₁, h₂⟩ := ih r rest
        exact ⟨x, mid, .act r h₁, h₂⟩
  · rintro ⟨x, mid, h₁, h₂⟩
    induction h₁ with
    | done => exact h₂
    | recv m ok _ ih => exact .recv m ok (ih h₂)
    | act r _ ih => exact .act r (ih h₂)

public theorem pure_iff {x : α} :
    Runs (.pure x) xs a ys ↔ x = a ∧ xs = ys := by
  constructor
  · intro h; cases h; exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩; exact .done

public theorem receive_iff {types : List HandshakeType} {m : Incoming} :
    Runs (ClientComp.receive types) xs m ys ↔ m.msg_type ∈ types ∧ xs = .incoming m :: ys := by
  constructor
  · intro h
    cases h with
    | recv _ ok rest => cases rest; exact ⟨ok, rfl⟩
  · rintro ⟨h, rfl⟩; exact .recv m h .done

public theorem perform_iff {op : ClientAction} {r : op.Result} :
    Runs (ClientComp.perform op) xs r ys ↔ xs = .action op r :: ys := by
  constructor
  · intro h
    cases h with
    | act _ rest => cases rest; rfl
  · rintro rfl; exact .act r .done

public theorem lift_iff {e : Except AlertDescription α} :
    Runs (liftM e : ClientComp α) xs a ys ↔ e = .ok a ∧ xs = ys := by
  cases e with
  | error err =>
    change Runs (.abort (.alert err)) xs a ys ↔ _
    constructor
    · intro h; cases h
    · rintro ⟨h, _⟩; cases h
  | ok x =>
    change Runs (.pure x) xs a ys ↔ _
    simp only [pure_iff, Except.ok.injEq]

end Runs
end TlsAuthentication
