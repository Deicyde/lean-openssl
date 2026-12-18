module
public import TlsAuthentication.Witness.DriverActions
public import TlsAuthentication.Witness.DriverInput

import all tls.Connection
import all tls.Connection.Driver
import all tls.Connection.State
import all tls.Records.Keys
import all tls.Records.Input
import all tls.Records.Output
import all tls.ClientComp
import all tls.Client
import all tls.Wire
import all tls.Wire.Presentation
import all tls.Wire.PresentationTheorems
import all tls.Random
import all HostComp
import all Partial
import Init.Data.Range.Lemmas

/-! # Delivering complete messages and chaining actual driver iterations -/
namespace TlsAuthentication.Witness.Site.Driver
open Spec.TlsConn Spec.TlsClient Spec.Tlsext Targets Foundations
open Spec (PartialComp HostComp)
open Handshake (Client address)

variable {s t : Client}

private theorem small_range (n : Nat) :
    ([:n] : Std.Legacy.Range).size = n := by
  simp [Std.Legacy.Range.size]

private theorem drain_loop (is : List Nat)
    (f : Nat → PUnit → AlertOp (ForInStep PUnit))
    (nonempty : is ≠ [])
    (first : ∀ i, Effect (f i .unit) s (.yield .unit) t)
    (stop : ∀ i, Effect (f i .unit) t (.done .unit) t) :
    Effect (forIn is PUnit.unit f) s .unit t := by
  cases is with
  | nil => contradiction
  | cons i is =>
    rw [List.forIn_cons]
    refine Effect.bind (first i) ?_
    cases is with
    | nil => rfl
    | cons j is =>
      dsimp only
      rw [List.forIn_cons]
      exact Effect.bind (stop j) (by rfl)

public theorem drain_one (ne : s.received.handshakeBytes ≠ [])
    (first : Effect receiveMessage s true t)
    (stop : Effect receiveMessage t false t) : Effect drainMessages s () t := by
  unfold drainMessages
  refine Effect.bind Effect.get ?_
  refine Effect.bind (m := t) (a := PUnit.unit) ?_ (by rfl)
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  apply drain_loop
  · intro h
    have len := congrArg List.length h
    rw [List.length_range',small_range] at len
    exact ne (List.length_eq_zero_iff.mp len)
  · intro i
    exact Effect.bind first (by rfl)
  · intro i
    exact Effect.bind stop (by rfl)

public def buffer (bs : Bytes) : AlertOp Unit := liftM (appendHandshakeBytes bs)

/-- A derivation for exactly n complete driver iterations followed by a
stop. The input length bound is checked against the original loop fuel. -/
public inductive Records : Nat → Client → Client → Prop where
  | done {s : Client} (stage : s.stage = .connected) : Records 0 s s
  | blocked {s t : Client} {r : Receiver}
      (open_ : s.receivedClose = false) (stage : s.stage = .handshake r)
      (read : Effect readRecord s none t) : Records 0 s t
  | more {s t u v z : Client} {r : Receiver} {bs : Bytes} {n : Nat}
      (open_ : s.receivedClose = false) (stage : s.stage = .handshake r)
      (read : Effect readRecord s (some (.handshake bs)) t)
      (append : Effect (buffer bs) t () u)
      (drain : Effect drainMessages u () v)
      (next : Records n v z) : Records (n+1) s z

private theorem records_loop (is : List Nat)
    (f : Nat → PUnit → AlertOp (ForInStep PUnit))
    (done : ∀ i (s : Client), s.stage = .connected → Effect (f i .unit) s (.done .unit) s)
    (stop : ∀ i (s : Client) t r, s.receivedClose = false → s.stage = .handshake r →
      Effect readRecord s none t → Effect (f i .unit) s (.done .unit) t)
    (step : ∀ i (s : Client) t u v r bs, s.receivedClose = false → s.stage = .handshake r →
      Effect readRecord s (some (.handshake bs)) t →
      Effect (liftM (appendHandshakeBytes bs)) t () u →
      Effect drainMessages u () v → Effect (f i .unit) s (.yield .unit) v)
    {n : Nat} (path : Records n s t) (fuel : n < is.length) :
    Effect (forIn is PUnit.unit f) s .unit t := by
  induction path generalizing is with
  | done stage =>
    cases is with
    | nil => contradiction
    | cons i is =>
      rw [List.forIn_cons]
      exact Effect.bind (done i _ stage) (by rfl)
  | blocked op stage read =>
    cases is with
    | nil => contradiction
    | cons i is =>
      rw [List.forIn_cons]
      exact Effect.bind (stop i _ _ _ op stage read) (by rfl)
  | more op stage read push pump _ ih =>
    cases is with
    | nil => simp at fuel
    | cons i is =>
      rw [List.forIn_cons]
      exact Effect.bind (step i _ _ _ _ _ _ op stage read push pump)
        (ih is (Nat.lt_of_succ_lt_succ fuel))

public theorem Records.run {n : Nat} (path : Records n s t)
    (fuel : n ≤ s.transport.input.length) :
    Effect (receiveRecords .handshake) s () t := by
  unfold receiveRecords
  refine Effect.bind Effect.get ?_
  refine Effect.bind (m := t) (a := PUnit.unit) ?_ (by rfl)
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  refine records_loop _ _ ?_ ?_ ?_ path ?_
  · intro i x stage
    refine Effect.bind Effect.get ?_
    simp only [Reading.continues,stage,Bool.not_false,Bool.or_true,↓reduceIte]
    rfl
  · intro i x y r op stage read
    refine Effect.bind Effect.get ?_
    simp only [Reading.continues,op,stage,Bool.not_true,Bool.false_or,Bool.false_eq_true,↓reduceIte]
    exact Effect.bind read (by rfl)
  · intro i x y u v r bs op stage read push pump
    refine Effect.bind Effect.get ?_
    simp only [Reading.continues,op,stage,Bool.not_true,Bool.false_or,Bool.false_eq_true,↓reduceIte]
    exact Effect.bind read (Effect.bind push (Effect.bind pump (by rfl)))
  · rw [List.length_range',small_range]
    exact Nat.lt_succ_of_le fuel

end TlsAuthentication.Witness.Site.Driver
