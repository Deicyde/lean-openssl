module

public import TlsAuthentication.Foundations.AnnotateActions
import all TlsAuthentication.Resume
import all TlsAuthentication.Targets.Client
import all tls.ClientComp
import all tls.Records.Keys
import all tls.Records.Output
import all tls.Random
import all tls.Wire
import all TlsAuthentication.Connect
import all TlsAuthentication.Bridge
import all tls.Connection.State
import all tls.Connection.Driver
import all Partial
import all HostComp

namespace TlsAuthentication.Targets.Recorder
open Spec Spec.TlsConn Spec.Tlsext

variable {α β : Type}

private inductive ByteOnly : HostComp α → Prop where
  | pure (x : α) : ByteOnly (.pure x)
  | call {next : UInt8 → HostComp α} (h : ∀ b, ByteOnly (next b)) :
      ByteOnly (.call .randomByte next)

private theorem ByteOnly.bind {p : HostComp α} {f : α → HostComp β}
    (h : ByteOnly p) (k : ∀ a, ByteOnly (f a)) : ByteOnly (p >>= f) := by
  induction h with
  | pure => exact k _
  | call _ ih => exact .call ih

private theorem ByteOnly.counters {p : HostComp α} (only : ByteOnly p)
    (ans : Answers) {n m : Count} (same : n .randomByte = m .randomByte) :
    (p.runFrom ans n).1 = (p.runFrom ans m).1 := by
  induction only generalizing n m with
  | pure => rfl
  | call _ ih =>
    rw [HostComp.runFrom, HostComp.runFrom, same]
    exact ih _ (by simp)

private theorem entropy (k : Nat) : ByteOnly (HostComp.randomBytes k) := by
  induction k with
  | zero => exact .pure _
  | succ k ih =>
    rw [HostComp.randomBytes]
    exact .bind (.call (fun _ => .pure _)) (fun _ => .bind ih (fun _ => .pure _))

private theorem source (addr : Vector UInt8 4) (n : Nat) : ByteOnly (seedSource addr n) := by
  unfold seedSource
  exact .bind (entropy n) (fun _ => .pure _)

private def Requests (p : OptionT HostComp α) : Prop := ByteOnly p.run

private theorem req_bind {p : OptionT HostComp α} {f : α → OptionT HostComp β}
    (h : Requests p) (t : ∀ x, Requests (f x)) : Requests (p >>= f) := by
  change ByteOnly (p.run >>= fun ret => match ret with
    | some x => (f x).run
    | none => pure none)
  apply ByteOnly.bind h
  rintro (_ | x)
  · exact .pure _
  · exact t x

private theorem req_source (addr : Vector UInt8 4) (n : Nat) :
    Requests (liftM (seedSource addr n)) := by
  change ByteOnly (seedSource addr n >>= fun x => pure (some x))
  exact .bind (source addr n) (fun _ => .pure _)

private theorem req_pure (x : α) : Requests (pure x) := ByteOnly.pure _
private theorem req_none : Requests (failure : OptionT HostComp α) := ByteOnly.pure _

private theorem primary (addr : Vector UInt8 4) (now : Nat) (g : Rng) (n : Nat) (a : Bytes) :
    Requests (primaryRequest addr now g n a) := by
  unfold primaryRequest
  repeat' first | apply req_none | apply req_pure | apply req_source | apply req_bind | (intro _) | dsimp only | split

private theorem secondary (addr : Vector UInt8 4) (now : Nat) (g : Rng) (b : Bool) (n : Nat) :
    Requests (secondaryRequest addr now g b n) := by
  unfold secondaryRequest
  repeat' first | apply req_none | apply req_pure | apply primary | apply req_bind | (intro _) | dsimp only | split

private theorem initial (addr : Vector UInt8 4) (now : Nat) (g : Rng) :
    Requests (instantiatePrimary addr now g) := by
  unfold instantiatePrimary
  split
  · apply req_pure
  · apply req_bind (req_source _ _)
    intro _
    split
    · apply req_pure
    · apply req_none

private theorem initial_child (addr : Vector UInt8 4) (now : Nat) (g : Rng) (b : Bool) :
    Requests (instantiateSecondary addr now g b) := by
  unfold instantiateSecondary
  repeat' first | apply req_none | apply req_pure | apply initial | apply primary | apply req_bind | (intro _) | dsimp only | split

private theorem all_chunks (addr : Vector UInt8 4) (now : Nat) (g : Rng) (b : Bool)
    (out : Bytes) (ks : List Nat) :
    Requests (ks.foldlM (fun (old,rng) k => do
      let (more,rng) ← secondaryRequest addr now rng b k
      pure (old ++ more,rng)) (out,g)) := by
  induction ks generalizing g out with
  | nil => apply req_pure
  | cons k rest ih =>
    rw [List.foldlM_cons]
    apply req_bind
    · apply req_bind (secondary _ _ _ _ _)
      rintro ⟨_,_⟩
      apply req_pure
    · rintro ⟨_,_⟩
      apply ih

private theorem draw_bytes (env : Env) (g : Rng) (source : RandomSource) (n : Nat) :
    Requests (g.draw env source n) := by
  unfold Rng.draw Spec.TlsConn.bytes
  apply req_bind (initial_child _ _ _ _)
  intro _
  apply all_chunks

private theorem replay_bytes (env : Env) (g : Rng) (xs : Trace) :
    ByteOnly (replayDraws env g xs) := by
  induction xs generalizing g with
  | nil => exact .pure _
  | cons x xs ih =>
    cases x with
    | incoming => exact ih _
    | action op answer =>
      cases op <;> try exact ih _
      rw [replayDraws]
      apply ByteOnly.bind (draw_bytes _ _ _ _)
      rintro (_ | ⟨_,_⟩)
      · exact .pure _
      · dsimp only
        split
        · exact ih _
        · exact .pure _

/-- The driver has already sampled the call time once. Replaying the
draws can start with zero clock requests because no draw reads the clock. -/
public theorem replay_count_eq (env : Env) (g : Rng) (xs : Trace) (ans : Answers)
    {n m : Count} (h : n .randomByte = m .randomByte) :
    ((replayDraws env g xs).runFrom ans n).1 =
      ((replayDraws env g xs).runFrom ans m).1 :=
  (replay_bytes _ _ _).counters ans h

end TlsAuthentication.Targets.Recorder
