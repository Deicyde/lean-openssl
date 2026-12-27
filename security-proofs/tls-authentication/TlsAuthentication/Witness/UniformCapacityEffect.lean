module

public import TlsAuthentication.Witness.UniformRng
import all tls.Connection
import all tls.Connection.State
import all tls.Connection.Driver
import all tls.Client
import all tls.ClientComp
import all tls.Records.Keys
import all tls.Records.Output
import all tls.Records.Input
import all tls.Alerts
import all tls.Wire
import all tls.Random
import all Spec
import all HostComp
import all Partial
import all Init.Data.Range.Basic
import Init.Data.Range.Lemmas

/-! # Host-free effects for complete, failed and looping operations -/
namespace TlsAuthentication.Witness.Site.Capacity
open Spec.TlsConn Spec.Tlsext Targets Foundations
open Spec (HostComp PartialComp)
open Driver (env)
open Handshake (Client)

/-- A command has no host effects, even on divergence. Postconditions
on returns are carried through the stateful interpretation. -/
private def Silent {α : Type} (p : Op α) (s : Client) (Q : α → Client → Prop) : Prop :=
  ∃ z, ((p env).run s).run = .pure z ∧ ∀ a t, z = .done (a,t) → Q a t

private def Done {α : Type} (p : AlertOp α) (s : Client) (Q : α → Client → Prop) : Prop :=
  Silent p.run s (fun z t => ∀ a, z = .ok a → Q a t)

private def Same (s t : Client) : Prop :=
  t.rng = s.rng ∧ t.stage = s.stage ∧ t.cfg = s.cfg

private def Frame {α : Type} (p : AlertOp α) : Prop :=
  ∀ s, Done p s (fun _ t => Same s t)

variable {α β : Type} {s t : Client} {P : α → Client → Prop} {Q : β → Client → Prop}

private theorem Silent.done {p : Op α} {a : α}
    (step : (p env).run s = Pure.pure (a,t)) (post : P a t) : Silent p s P := by
  refine ⟨.done (a,t),step,?_⟩
  intro _ _ eq
  cases eq
  exact post

private theorem Silent.bind {p : Op α} {f : α → Op β} (h : Silent p s P)
    (rest : ∀ a t, P a t → Silent (f a) t Q) : Silent (p >>= f) s Q := by
  obtain ⟨z,run,post⟩ := h
  unfold Silent
  have step : ((p >>= f) env).run s =
      ((p env).run s >>= fun (a,t) => (f a env).run t) := rfl
  have eq : (p env).run s = HostComp.pure z := run
  rw [step,eq]
  match z with
  | .loops => exact ⟨.loops,rfl,by intro a t h; cases h⟩
  | .done (a,t) => exact rest a t (post a t rfl)

private theorem Silent.pure {a : α} (post : P a s) : Silent (pure a) s P :=
  Silent.done rfl post

private theorem Silent.weaken {p : Op α} {R : α → Client → Prop}
    (h : Silent p s P) (last : ∀ a t, P a t → R a t) : Silent p s R := by
  obtain ⟨z,run,post⟩ := h
  exact ⟨z,run,fun a t eq => last a t (post a t eq)⟩

private theorem Done.step {p : AlertOp α} {a : α}
    (step : (p.run env).run s = Pure.pure (.ok a,t)) (post : P a t) : Done p s P := by
  apply Silent.done step
  intro b e
  cases e
  exact post

private theorem Done.pure {a : α} (post : P a s) : Done (pure a) s P :=
  Done.step rfl post

private theorem Done.error {p : AlertOp α} {e : Failure}
    (step : (p.run env).run s = Pure.pure (.error e,t)) : Done p s P := by
  apply Silent.done step
  intro a h
  cases h

private theorem Done.throw (e : Failure) : Done (throw e) s P :=
  Done.error (e := e) (t := s) rfl

private theorem Done.bind {p : AlertOp α} {f : α → AlertOp β} (h : Done p s P)
    (rest : ∀ a t, P a t → Done (f a) t Q) : Done (p >>= f) s Q := by
  change Silent (p.run >>= ExceptT.bindCont f) s _
  apply Silent.bind h
  intro v t hv
  cases v with
  | ok a => exact rest a t (hv a rfl)
  | error e =>
    exact Silent.pure (a := Except.error e) (by intro a eq; cases eq)

private theorem Done.weaken {p : AlertOp α} {R : α → Client → Prop}
    (h : Done p s P) (last : ∀ a t, P a t → R a t) : Done p s R :=
  Silent.weaken h (fun _ t hz a e => last a t (hz a e))

private theorem Done.get {f : Client → AlertOp α}
    (h : Done (f s) s P) : Done ((get : AlertOp Client) >>= f) s P := h

private theorem Done.next {p : AlertOp α} {f : α → AlertOp β} {a : α}
    (step : (p.run env).run s = Pure.pure (.ok a,t)) (h : Done (f a) t Q) :
    Done (p >>= f) s Q := by
  refine Done.bind (P := fun x u => a = x ∧ t = u) (Done.step step ⟨rfl,rfl⟩) ?_
  rintro _ _ ⟨rfl,rfl⟩
  exact h

private theorem Same.trans {u : Client} (first : Same s t) (last : Same t u) : Same s u :=
  ⟨last.1.trans first.1,last.2.1.trans first.2.1,last.2.2.trans first.2.2⟩

private theorem Frame.bind {p : AlertOp α} {f : α → AlertOp β} (h : Frame p)
    (next : ∀ x, Frame (f x)) : Frame (p >>= f) := by
  intro s
  exact (h s).bind (fun a t ha => (next a t).weaken (fun _ _ hx => ha.trans hx))

private theorem Frame.pure (a : α) : Frame (pure a) :=
  fun _ => Done.pure ⟨rfl,rfl,rfl⟩

private theorem Frame.get : Frame (get : AlertOp Client) :=
  fun s => Done.step (a := s) (t := s) rfl ⟨rfl,rfl,rfl⟩

private theorem Frame.throw (e : Failure) : Frame (throw e : AlertOp α) :=
  fun _ => Done.throw _

private theorem Frame.except (x : Except Failure α) : Frame (liftM x : AlertOp α) := by
  cases x with
  | ok y => exact Frame.pure y
  | error e => exact Frame.throw e

private theorem Frame.direct {p : AlertOp α}
    (h : ∀ s, ∃ a t, (p.run env).run s = Pure.pure (.ok a,t) ∧ Same s t) : Frame p := by
  intro s
  obtain ⟨a,t,step,post⟩ := h s
  exact Done.step step post

private def Holds (I : Client → Prop) (p : AlertOp α) : Prop :=
  ∀ s, I s → Done p s (fun _ t => I t)

variable {I : Client → Prop}

private theorem Holds.bind {p : AlertOp α} {f : α → AlertOp β} (h : Holds I p)
    (next : ∀ x, Holds I (f x)) : Holds I (p >>= f) := by
  intro s hs
  exact (h s hs).bind (fun a t ha => next a t ha)

private theorem Holds.pure (a : α) : Holds I (pure a) :=
  fun _ h => Done.pure h

private theorem Holds.throw (e : Failure) : Holds I (throw e : AlertOp α) :=
  fun _ _ => Done.throw _

private theorem Holds.loop {r : Std.Legacy.Range} {a : α}
    {f : Nat → α → AlertOp (ForInStep α)} (body : ∀ i x, Holds I (f i x)) :
    Holds I (forIn r a f) := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  generalize List.range' _ _ _ = is
  induction is generalizing a with
  | nil =>
    rw [List.forIn_nil]
    exact Holds.pure _
  | cons i is ih =>
    rw [List.forIn_cons]
    apply Holds.bind (body i a)
    rintro (_ | _)
    · exact Holds.pure _
    · exact ih

private theorem Frame.loop {r : Std.Legacy.Range} {a : α}
    {f : Nat → α → AlertOp (ForInStep α)} (body : ∀ i x, Frame (f i x)) :
    Frame (forIn r a f) := by
  intro s
  have b (i : Nat) (x : α) : Holds (Same s) (f i x) :=
    fun t ht => (body i x t).weaken fun _ _ h => ht.trans h
  exact Holds.loop b s ⟨rfl,rfl,rfl⟩

end TlsAuthentication.Witness.Site.Capacity
