module
public import TlsAuthentication.Witness.ClientAcceptance
public import TlsAuthentication.Witness.ClientSteps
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

/-! # Executing action segments of the upstream TLS driver

An effect is an equality of the original partial host computation, so a
successful action segment has no hidden host calls. Draws are included only
when their transitions have been established for the actual generator.
-/
namespace TlsAuthentication.Witness.Site.Driver
open Spec.TlsConn Spec.TlsClient Spec.Tlsext Targets Foundations
open Spec (PartialComp HostComp)
open Handshake (Client address)

@[expose] public def env : Env := ⟨address,epoch⟩

@[expose] public def Effect {α : Type} (p : AlertOp α) (s : Client) (a : α) (t : Client) : Prop :=
  (p.run env).run s = pure (.ok a,t)

variable {α β : Type} {s m t : Client} {a : α} {b : β}

public theorem Effect.bind {p : AlertOp α} {f : α → AlertOp β}
    (h : Effect p s a m) (j : Effect (f a) m b t) : Effect (p >>= f) s b t := by
  change ((p.run env).run s >>= fun (x,s') => ((ExceptT.bindCont f x) env).run s') = _
  unfold Effect at h
  rw [h]
  exact j

public theorem Effect.get : Effect (get : AlertOp Client) s s s := by rfl
public theorem Effect.pure : Effect (pure a) s a s := by rfl

private theorem op_step {p : Op α} {f : α → Op β}
    (h : (p env).run s = pure (a,m)) (j : (f a env).run m = pure (b,t)) :
    ((p >>= f) env).run s = pure (b,t) := by
  change ((p env).run s >>= fun (x,i) => (f x env).run i) = _
  rw [h]
  exact j

public theorem Effect.caught {p : AlertOp α} {f : Failure → AlertOp α}
    (h : Effect p s a t) : Effect (tryCatch p f) s a t := by
  unfold Effect
  change (((ExceptT.tryCatch p f).run) env).run s = _
  unfold ExceptT.tryCatch ExceptT.run
  unfold Effect at h
  apply op_step (p := p.run) (a := (Except.ok a : Except Failure α)) (m := t)
  · exact h
  rfl

private theorem resume_ok {p : ClientComp Unit} (h : Effect (runUntilReceive p) s () t) :
    Effect (resume p) s () t := by
  unfold resume
  exact Effect.bind Effect.get (Effect.caught h)

public def action (op : ClientAction) : AlertOp op.Result := runAction op

/-- Exactly the actions between two blocking reads, or the final actions. -/
public inductive Segment : Trace → Client → Client → Prop where
  | nil {st : Client} : Segment [] st st
  | act {op : ClientAction} {x : op.Result} {tr : Trace} {i j k : Client}
      (one : Effect (action op) i x j) (rest : Segment tr j k) :
      Segment (.action op x :: tr) i k

private theorem Segment.execute {tr xs : Trace} {p : ClientComp Unit}
    (seg : Segment tr s m) (path : Runs p (tr ++ xs) () [])
    (step : ∀ q, Runs q xs () [] → Effect (runUntilReceive q) m () t) :
    Effect (runUntilReceive p) s () t := by
  induction seg generalizing p with
  | nil => exact step p path
  | act one rest ih =>
    rw [List.cons_append] at path
    cases path with
    | act _ next =>
      rw [runUntilReceive]
      exact Effect.bind one (ih next step)

public theorem Segment.finish {tr : Trace} {p : ClientComp Unit}
    (seg : Segment tr s t) (path : Runs p tr () []) :
    Effect (resume p) s () {t with stage := .connected} := by
  apply resume_ok
  apply seg.execute (xs := []) (by simpa using path)
  intro q run
  cases run
  rw [runUntilReceive]
  rfl

@[expose] public def Expects (r : Receiver) (x : Incoming) (xs : Trace) : Prop :=
  x.msg_type ∈ r.types ∧ Runs (r.resume x) xs () []

private theorem wait_raw {tr xs : Trace} {x : Incoming} {p : ClientComp Unit}
    (seg : Segment tr s t) (path : Runs p (tr ++ .incoming x :: xs) () []) :
    ∃ r, Expects r x xs ∧ Effect (runUntilReceive p) s () {t with stage := .handshake r} := by
  induction seg generalizing p with
  | nil =>
    rw [List.nil_append] at path
    cases path with
    | @recv types next _ _ _ _ ok rest =>
      refine ⟨⟨types,next⟩,⟨ok,rest⟩,?_⟩
      rw [runUntilReceive]
      rfl
  | act one rest ih =>
    rw [List.cons_append] at path
    cases path with
    | act _ next =>
      obtain ⟨r,ok,run⟩ := ih next
      refine ⟨r,ok,?_⟩
      rw [runUntilReceive]
      exact Effect.bind one run

public theorem Segment.wait {tr xs : Trace} {x : Incoming} {p : ClientComp Unit}
    (seg : Segment tr s t) (path : Runs p (tr ++ .incoming x :: xs) () []) :
    ∃ r, Expects r x xs ∧ Effect (resume p) s () {t with stage := .handshake r} := by
  obtain ⟨r,ok,run⟩ := wait_raw seg path
  exact ⟨r,ok,resume_ok run⟩


end TlsAuthentication.Witness.Site.Driver
