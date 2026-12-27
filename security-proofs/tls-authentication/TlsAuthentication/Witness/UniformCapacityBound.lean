module

public import TlsAuthentication.Witness.UniformCapacityRoom
import all TlsAuthentication.Witness.UniformCapacityRoom
import all TlsAuthentication.Witness.UniformCapacityProgram
import all TlsAuthentication.Witness.DriverActions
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

/-! # From quantitative protocol bounds to absence of host effects -/
namespace TlsAuthentication.Witness.Site.Capacity
open Spec.TlsConn Spec.Tlsext Targets Foundations
open Spec (HostComp PartialComp)
open Driver (env)
open Handshake (Client)

/-- Count every request, including requests on branches ending in failure
or divergence. The continuation depends on the actual generator's answer.
A missing answer is never assumed to signal a termination or a rejection. -/
@[expose] public def Charge (g : Rng) (n : Nat) :
    (op : ClientAction) → (op.Result → Rng → Nat → Prop) → Prop
  | .draw source width, f => (0 < width ∧ width < 65536) ∧ 0 < n ∧
      ∀ bs h, (g.draw env source width).run = .pure (some (bs,h)) → f bs h (n-1)
  | .now, f => f env.now g n
  | .send _, f => f () g n
  | .sendChangeCipherSpec, f => f () g n
  | .setReadKeys _, f => f () g n
  | .setWriteKeys _, f => f () g n
  | .updateReadKeys _, f => f () g n

@[expose] public def Within {α : Type} (Q : α → Rng → Nat → Prop) :
    ClientComp α → Rng → Nat → Prop
  | .pure a, g, n => Q a g n
  | .action op k, g, n => Charge g n op (fun x h j => Within Q (k x) h j)
  | .awaitMessage _ k, g, n => ∀ m, Within Q (k m) g n
  | .abort _, _, _ | .loops, _, _ => True

variable {α β : Type} {g : Rng} {n : Nat} {P : α → Rng → Prop}
  {Q : β → Rng → Prop} {R : α → Rng → Nat → Prop}

private theorem Advance.mono {op : ClientAction} {f q : op.Result → Rng → Prop}
    (step : Advance g op f) (next : ∀ x h, f x h → q x h) : Advance g op q := by
  cases op <;> rw [Advance] at step ⊢
  case draw =>
    obtain ⟨v,t,eq,h⟩ := step
    exact ⟨v,t,eq,next v t h⟩
  all_goals exact next _ _ step

private theorem Charge.advance {op : ClientAction} {f : op.Result → Rng → Nat → Prop}
    {q : op.Result → Rng → Prop} (h : Room n g) (step : Charge g n op f)
    (next : ∀ x t j, f x t j → Room j t → q x t) : Advance g op q := by
  cases op <;> rw [Charge] at step <;> rw [Advance]
  case draw src width =>
    obtain ⟨hw,pos,k⟩ := step
    cases n with
    | zero => contradiction
    | succ j =>
      obtain ⟨v,t,run,left⟩ := h.draw src width hw
      exact ⟨v.toList,t,run,next _ _ j (k _ _ run) left⟩
  all_goals exact next _ _ n step h

/-- A count bound on the protocol implies that each actual generator
request succeeds without any call to the host. -/
public theorem Within.program {p : ClientComp α} (h : Within R p g n) (room : Room n g)
    (done : ∀ a t j, R a t j → Room j t → P a t) : Program P p g := by
  induction p generalizing g n with
  | pure a =>
    rw [Within] at h
    exact done _ _ _ h room
  | action op k ih =>
    rw [Within] at h
    rw [Program]
    exact h.advance room (fun x _ _ hx next => ih x hx next)
  | awaitMessage types k ih =>
    rw [Within] at h
    rw [Program]
    exact fun m => ih m (h m) room
  | abort | loops => trivial

public theorem Program.bind {p : ClientComp α} {f : α → ClientComp β}
    (first : Program P p g) (rest : ∀ a t, P a t → Program Q (f a) t) :
    Program Q (p >>= f) g := by
  change Program Q (ClientComp.bind p f) g
  induction p generalizing g with
  | pure a =>
    rw [ClientComp.bind]
    exact rest a g first
  | action op k ih =>
    rw [Program] at first
    rw [ClientComp.bind,Program]
    exact first.mono (fun x _ hx => ih x hx)
  | awaitMessage types k ih =>
    rw [Program] at first
    rw [ClientComp.bind,Program]
    exact fun m => ih m (first m)
  | abort | loops => trivial

private theorem Program.except (p : Except AlertDescription α)
    (ok : ∀ x, P x g) : Program P (liftM p : ClientComp α) g := by
  cases p with
  | ok a => exact ok a
  | error => trivial

private theorem Program.internal (p : Option α) (ok : ∀ x, P x g) :
    Program P (orInternal p) g := by
  cases p with
  | some a => exact ok a
  | none => trivial

private theorem Program.request {src : RandomSource} {width : Nat}
    (h : Room (n+1) g) (hw : 0 < width ∧ width < 65536) :
    Program (fun _ t => Room n t) (ClientComp.perform (.draw src width)) g := by
  obtain ⟨v,t,run,post⟩ := h.draw src width hw
  exact ⟨v.toList,t,run,post⟩

end TlsAuthentication.Witness.Site.Capacity
