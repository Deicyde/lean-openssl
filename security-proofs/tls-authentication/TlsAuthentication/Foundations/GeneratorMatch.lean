module

public import TlsAuthentication.Foundations.GeneratorMatchCost
public import TlsAuthentication.Foundations.GeneratorCapture
import all tls.Connection.State
import all tls.Random
import all HostComp
import all Partial

/-!
# Fixed-route generator membership tests

A real first request implies acceptance whenever its output is listed.
In the replacement experiment, acceptance implies membership of the
ideal prefix, even when no successful real first request is assumed.
The auxiliary input length and host part are fixed by one player.
-/

namespace TlsAuthentication.Foundations.Generator.Match
open Targets Circuit Spec.TlsConn

variable {Ω S : Type} {d : Deployment Ω S} {plan : ServicePlan S} {en : Enrollment Ω}
  {k width : Nat} {targets : List Bytes} {ω : Ω} {bs tape : Bytes}

attribute [local irreducible] Test Oracle.run Rng.setup Rng.draw query player

public theorem real (req : FirstRequest d ω bs k) (size : (Probe.aux d plan en ω).length = width)
    (long : 32 ≤ tape.length) (member : bs ∈ targets) :
    Test d plan en ω (player k width targets) false tape := by
  obtain ⟨rng, setup, replies⟩ := req.replies
  simp only [Test, setup]
  apply (guess (k := k) (targets := targets) (step := query d ω false)
    (s := {rng, ideal := tape}) size).mpr
  refine ⟨bs, member, ?_⟩
  have reply : (query d ω false {rng, ideal := tape} (Probe.request k)).2 =
      true :: octets bs := replies tape long false
  rw [reply]
  exact fun _ _ => rfl

private theorem ideal_reply (d : Deployment Ω S) (ω : Ω) (rng : Rng) (tape : Bytes)
    (k : Nat) :
    let reply := (query d ω true {rng, ideal := tape} (Probe.request k)).2
    reply = [false] ∨ reply = true :: octets (tape.take 32) := by
  by_cases zero : k = 0
  · simp [query, Probe.request, zero]
  by_cases within : k ≤ d.limits.rounds
  · cases hx : (rng.draw ⟨d.address, (d.publicInput ω).epoch⟩ .publicDrbg 32).run.runFrom
        (d.host ω k) (fun _ => 0) with
    | mk out counts =>
      cases out with
      | none => simp [query, Probe.request, zero, Nat.not_lt.mpr within, hx]
      | some pair =>
        rcases pair with ⟨bs, next⟩
        by_cases fits : counts .randomByte ≤ d.limits.bytesPerPart
        · by_cases long : 32 ≤ tape.length
          · exact Or.inr (first_reply (Nat.pos_of_ne_zero zero) within hx fits long true)
          · simp [query, Probe.request, zero, Nat.not_lt.mpr within, hx, Nat.lt_of_not_ge long]
        · simp [query, Probe.request, zero, Nat.not_lt.mpr within, hx, Nat.lt_of_not_ge fits]
  · simp [query, Probe.request, Nat.lt_of_not_ge within]

/-- The forward direction needs no setup, route or successful-draw
hypothesis. The success flag excludes all rejected requests. -/
public theorem ideal (size : (Probe.aux d plan en ω).length = width) (long : 32 ≤ tape.length)
    (lengths : ∀ bs ∈ targets, bs.length = 32)
    (ok : Test d plan en ω (player k width targets) true tape) :
    tape.take 32 ∈ targets := by
  unfold Test at ok
  dsimp only at ok
  split at ok
  · exact ok.elim
  · rename_i rng setup
    obtain ⟨t, mem, agrees⟩ := (guess (k := k) (targets := targets) (step := query d ω true)
      (s := {rng, ideal := tape}) size).mp ok
    rcases ideal_reply d ω rng tape k with rejected | good
    · rw [rejected] at agrees
      exact (Bool.false_ne_true (agrees 0 (by decide))).elim
    · rw [good] at agrees
      rw [agrees_eq (List.length_take_of_le long) (lengths t mem) agrees]
      exact mem

end TlsAuthentication.Foundations.Generator.Match
