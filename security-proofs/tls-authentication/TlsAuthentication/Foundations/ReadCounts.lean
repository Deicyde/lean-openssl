module

public import TlsAuthentication.Foundations.ReadPhysical
public import TlsAuthentication.Foundations.AnnotateAt
import all tls.Connection.State
import all tls.Records.Input
import all tls.Client
import all tls.Alerts
import all tls.Wire
import all HostComp
import all Partial
import all Init.Data.Range.Basic
import Init.Data.Range.Lemmas

/-! # Host requests are unchanged by record decoding, discard and alert processing -/

namespace TlsAuthentication.Targets.Recorder
open Spec Spec.TlsConn Spec.Tlsext

namespace ReadEffect
variable {α β : Type} {p : AlertOp α}

private def Static (p : AlertOp α) : Prop :=
  ∀ {ans n env s a t m}, At ans n p env s a t m → m = n

private theorem direct (eq : ∀ env s ans n, (((p.run.run env).run s).run.runFrom ans n).2 = n) :
    Static p := by
  intro ans n env s a t m h
  exact (congrArg Prod.snd h).symm.trans (eq env s ans n)

private theorem Static.bind {f : α → AlertOp β} (h : Static p) (rest : ∀ a, Static (f a)) :
    Static (p >>= f) := by
  intro ans n env s b t m step
  obtain ⟨a,u,i,first,last⟩ := at_bind step
  exact (rest a last).trans (h first)

private theorem Static.except (x : Except Failure α) : Static (liftM x : AlertOp α) := by
  cases x <;> exact direct (fun _ _ _ _ => rfl)

private theorem Static.loop {range : Std.Legacy.Range} {init : β}
    {f : Nat → β → AlertOp (ForInStep β)} (h : ∀ i acc, Static (f i acc)) :
    Static (forIn range init f) := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  generalize List.range' _ _ _ = is
  induction is generalizing init with
  | nil =>
    rw [List.forIn_nil]
    exact direct (fun _ _ _ _ => rfl)
  | cons i is ih =>
    rw [List.forIn_cons]
    apply Static.bind (h _ _)
    rintro (a | a)
    · exact direct (fun _ _ _ _ => rfl)
    · exact ih

private theorem read (accept : State → Fragment → Except Failure α) :
    Static (readWith accept) := by
  unfold readWith
  apply Static.bind (direct (fun _ _ _ _ => rfl))
  intro s
  dsimp only
  split
  case' h_2 => exact direct (fun _ _ _ _ => rfl)
  apply Static.bind (Static.except _)
  intro _
  split
  · exact direct (fun _ _ _ _ => rfl)
  apply Static.bind (direct (fun _ _ _ _ => rfl))
  intro _
  apply Static.bind (Static.except _)
  rintro ⟨frag,_⟩
  apply Static.bind (Static.except _)
  intro x
  split <;> split <;> exact direct (fun _ _ _ _ => rfl)

private theorem drop : Static dropRecord := by
  unfold dropRecord
  apply Static.bind (direct (fun _ _ _ _ => rfl))
  intro s
  split
  · exact direct (fun _ _ _ _ => rfl)
  · exact direct (fun _ _ _ _ => rfl)
  apply Static.bind (direct (fun _ _ _ _ => rfl))
  intro st
  apply Static.bind
  · apply Static.loop
    intro i a
    apply Static.bind (read _)
    rintro (_ | _)
    · exact direct (fun _ _ _ _ => rfl)
    rename_i frag
    cases frag with
    | skipped => exact direct (fun _ _ _ _ => rfl)
    | content ty bs =>
      dsimp only
      split <;> exact direct (fun _ _ _ _ => rfl)
  rintro ⟨(_|_),_⟩ <;> exact direct (fun _ _ _ _ => rfl)

private theorem branch {q : AlertOp α} {c : Prop} [Decidable c]
    (hp : Static p) (hq : Static q) : Static (if c then p else q) := by
  split <;> assumption

private theorem check (legacy : Bool) (bs : Bytes) : Static (checkAlert legacy bs) := by
  unfold checkAlert
  apply Static.bind (direct (fun _ _ _ _ => rfl))
  intro s
  dsimp only
  repeat' first
    | exact direct (fun _ _ _ _ => rfl)
    | apply branch
    | refine Static.bind ?_ (fun _ => ?_)
    | split

private theorem alert (legacy : Bool) (bs : Bytes) :
    Static (receiveAlertRecord legacy bs) := by
  unfold receiveAlertRecord
  apply Static.bind (check _ _)
  rintro (_ | ⟨peer,fatal⟩)
  · exact direct (fun _ _ _ _ => rfl)
  apply Static.bind (direct (fun _ _ _ _ => rfl))
  intro _
  split <;> exact direct (fun _ _ _ _ => rfl)

end ReadEffect

variable {ans : Answers} {n m : Count} {env : Env} {s t : State}
  {r : Option RecordContent} {u : Unit} {bytes : Bytes}

public theorem read_counts (h : At ans n readRecord env s r t m) : m = n := by
  unfold readRecord at h
  exact ReadEffect.read _ h

public theorem alert_counts (h : At ans n (receiveAlertRecord false bytes) env s u t m) :
    m = n := ReadEffect.alert _ _ h

public theorem drop_counts (h : At ans n dropRecord env s u t m) : m = n :=
  ReadEffect.drop h

end TlsAuthentication.Targets.Recorder
