module

public import TlsAuthentication.Foundations.ShapeDefs
public import TlsAuthentication.Targets.Records
public import TlsAuthentication.Resume

/-! # Reassembling the output stream independently of partial BIO drains -/

namespace TlsAuthentication.Targets.Recorder
open Spec.TlsConn Spec.Tlsext

/-- The clear epoch constrains what can be appended by an output action.
Later writes are left unrestricted because only the two hellos matter. -/
@[expose] public def WriteStep (step : Step) (k : Option TrafficKeys) (ccs : Bool)
    (added : Bytes) (k' : Option TrafficKeys) (ccs' : Bool) : Prop :=
  match step with
  | .action (.send messages) _ =>
    k = none → (ccs = false → ∀ m ∈ messages, m.length < 65536) →
      ClearRecords added messages.flatten ∧ k' = none ∧ ccs' = ccs
  | .action .sendChangeCipherSpec _ =>
    ClearRecords added [] ∧ k' = k ∧ ccs' = true
  | .action (.setWriteKeys _) _ => True
  | _ => added = [] ∧ k' = k ∧ ccs' = ccs

public inductive WriteRun : Option TrafficKeys → Bool → Trace → Bytes →
    Option TrafficKeys → Bool → Prop where
  | nil {k c} : WriteRun k c [] [] k c
  | cons {k c x added k' c' xs out last done}
      (step : WriteStep x k c added k' c')
      (rest : WriteRun k' c' xs out last done) :
      WriteRun k c (x :: xs) (added ++ out) last done

/-- The initial client starts with no write key and has sent no CCS. -/
@[expose] public def Written (xs : Trace) (out : Bytes) (keys : Option TrafficKeys) (ccs : Bool) :
    Prop := WriteRun none false (visible xs) out keys ccs

public theorem Written.start : Written [] [] none false := .nil

public theorem WriteRun.snoc {k c xs out mid flag last done x added}
    (h : WriteRun k c xs out mid flag) (a : WriteStep x mid flag added last done) :
    WriteRun k c (xs ++ [x]) (out ++ added) last done := by
  induction h with
  | nil => simpa using WriteRun.cons a .nil
  | cons head _ ih =>
    rw [List.cons_append, List.append_assoc]
    exact .cons head (ih a)

public theorem Written.recv {xs out keys ccs} (h : Written xs out keys ccs) (m : Incoming) :
    Written (xs ++ [.incoming m]) out keys ccs := by
  unfold Written at *
  rw [visible_append]
  rw [show visible [.incoming m] = [.incoming m] from rfl]
  simpa only [List.append_nil] using
    h.snoc (x := .incoming m) (added := []) (last := keys) (done := ccs) ⟨rfl, rfl, rfl⟩

end TlsAuthentication.Targets.Recorder

namespace TlsAuthentication.Targets

public theorem ClearRecords.append {a b x y : Bytes} (h : ClearRecords a x)
    (t : ClearRecords b y) : ClearRecords (a ++ b) (x ++ y) := by
  induction h with
  | nil => simpa using t
  | handshake small _ ih =>
    rw [List.append_assoc, List.append_assoc]
    exact .handshake small ih
  | other kind small _ ih =>
    rw [List.append_assoc]
    exact .other kind small ih

end TlsAuthentication.Targets
