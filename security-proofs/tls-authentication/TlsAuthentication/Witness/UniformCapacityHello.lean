module

public import TlsAuthentication.Witness.UniformCapacityBound
import all TlsAuthentication.Witness.UniformCapacityBound
import all TlsAuthentication.Witness.UniformCapacityProgram
import all TlsAuthentication.Witness.DriverActions
import all tls.Messages.ClientHello
import all tls.Messages.KeyExchange
import all tls.Messages.Session
import all tls.Messages.Authentication
import all tls.Messages.HelloChecks
import all tls.Wire.Presentation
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

/-! # Three initial requests and at most two further requests on retry -/
namespace TlsAuthentication.Witness.Site.Capacity
open Spec.TlsConn Spec.Tlsext Targets Foundations
open Spec (HostComp PartialComp)
open Driver (env)
open Handshake (Client)

open Spec.TlsClient Spec.Tlsext.Presentation
open ClientComp (perform receive)
variable {α β : Type} {g : Rng} {n : Nat} {Q : β → Rng → Prop}

private theorem internal {x : Option α} {f : α → ClientComp β}
    (rest : ∀ a, Program Q (f a) g) : Program Q (orInternal x >>= f) g := by
  cases x with
  | none => trivial
  | some a => exact rest a

private theorem checked {x : Except AlertDescription α} {f : α → ClientComp β}
    (rest : ∀ a, Program Q (f a) g) :
    Program Q ((liftM x : ClientComp α) >>= f) g := by
  cases x with
  | error => trivial
  | ok a => exact rest a

private theorem choice {p : Prop} [Decidable p] {x y : ClientComp α} {P : α → Rng → Prop}
    (left : Program P x g) (right : Program P y g) :
    Program P (if p then x else y) g := by
  split
  · exact left
  · exact right

private theorem request {src : RandomSource} {width : Nat} {f : Bytes → ClientComp β}
    (room : Room (n+1) g) (hw : 0 < width ∧ width < 65536)
    (rest : ∀ bs t, Room n t → Program Q (f bs) t) :
    Program Q (perform (.draw src width) >>= f) g :=
  Program.bind (Program.request room hw) rest

private theorem key_share (group : NamedGroup) (h : Room (n+2) g) :
    Program (fun _ t => Room n t) (keyShare group) g := by
  unfold keyShare
  apply choice
  · refine request h (by decide) ?_
    intro seed t ht
    apply internal
    intro d
    apply internal
    intro z
    apply choice
    · trivial
    · refine request ht (by decide) ?_
      intro bytes u hu
      apply internal
      intro a
      split
      · apply internal
        exact fun _ => hu
      · trivial
  · apply choice
    · refine request (h.shrink (m := n+1) (by omega)) (by decide) ?_
      intro bytes t ht
      apply internal
      intro a
      apply internal
      exact fun _ => ht
    · trivial

private theorem first_hello (root : Bytes) (h : Room (n+3) g) :
    Program (fun _ t => Room n t) (buildClientHello (config root)) g := by
  unfold buildClientHello
  refine request h (by decide) ?_
  intro random s hs
  refine request hs (by decide) ?_
  intro sid t ht
  have drawn : Program (fun _ u => Room n u) ((config root).keyShareGroups.mapM keyShare) t := by
    change Program _ (keyShare NamedGroup.x25519 >>= fun k => pure [k]) t
    apply Program.bind (P := fun _ u => Room n u)
    · unfold keyShare
      simp only [show (NamedGroup.x25519 == NamedGroup.X25519MLKEM768) = false by decide +kernel,
        Bool.false_eq_true,beq_self_eq_true,↓reduceIte]
      refine request ht (by decide) ?_
      intro bs u hu
      apply internal
      intro a
      apply internal
      exact fun _ => hu
    · exact fun _ _ hu => hu
  apply Program.bind drawn
  intro keys u hu
  apply internal
  intro r
  apply internal
  exact fun _ => hu

private theorem returned {x : α} {f : α → ClientComp β}
    (rest : Program Q (f x) g) : Program Q ((pure x : ClientComp α) >>= f) g := rest

private theorem retry_hello (cfg : Config) (hello : Hello) (retry : ServerHello)
    (h : Room (n+2) g) :
    Program (fun _ t => Room n t) (buildClientHello2 cfg hello retry) g := by
  unfold buildClientHello2
  dsimp only
  split
  · apply returned
    apply internal
    exact fun _ => h.shrink (by omega : n ≤ n+2)
  apply internal
  intro group
  apply Program.bind (key_share group h)
  intro key t ht
  apply returned
  apply internal
  exact fun _ => ht

private theorem server_hello (hello : Hello) (msg : Incoming) :
    Program (fun _ t => t = g) (readServerHello hello msg) g := by
  unfold readServerHello
  apply checked
  intro fields
  dsimp only
  apply choice
  · apply checked
    intro _
    trivial
  split
  · apply returned
    apply checked
    intro exchange
    split
    · exact (rfl : g = g)
    · trivial
  · trivial

end TlsAuthentication.Witness.Site.Capacity
