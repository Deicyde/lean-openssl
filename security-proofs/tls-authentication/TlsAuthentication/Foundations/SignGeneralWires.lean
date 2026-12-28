module

public import TlsAuthentication.Foundations.SignGeneralCausal
public import TlsAuthentication.Foundations.SignaturePayload
import all TlsAuthentication.Foundations.SignatureInput
import all TlsAuthentication.Foundations.ReplayInputPublic
import all TlsAuthentication.Foundations.ReplayInputBits

/-! # Zero-filled reads on the actual oracle input

The public input and every reply are self-delimiting. Reading the tape
up to a fixed round determines the next request. At the terminal round
it determines a single signature payload for the actual client.
-/

namespace TlsAuthentication.Foundations.Signatures.Order
open Targets Experiment Circuit Spec.TlsConn
open scoped Classical

variable {Ω S : Type} {srv : Server S} {s : S} {p : PublicInput}
  {h : History} {coins : Nat → Bytes} {slots i : Nat} {rs ts : List Row}

/-- The terminal output uses only the checked client flight and the directory. -/
@[expose] public noncomputable def terminal (p : PublicInput) (w : Flight) : Oracle.Move :=
  if ok : ∃ m, Copies p w m then Classical.choose ok else idle

public theorem terminal_copies {r : Recorder} {addr : Vector UInt8 4}
    {x : Sample} {v : Observation} {last : Spec.TlsConn.State} {t : Trace} {b : Wire}
    {w : Flight} (cap : Captured r addr x v last t b w) (allowed : p.Allows p.cfg.host w.key) :
    Copies p w (terminal p w) := by
  have ok := captured_copies cap allowed
  rw [terminal,dite_eq_left ok]
  exact Classical.choose_spec ok

@[expose] public def Encoded (b : Bits) : Prop :=
  b = [false] ∨ ∃ x, b = true :: octets x

@[expose] public def Framed (rs : List Row) : Prop := ∀ r ∈ rs, Encoded r.2

public theorem ValidRows.framed (ok : ValidRows srv s p h coins slots i rs) : Framed rs := by
  induction ok with
  | nil => intro _ e; cases e
  | cons step _ ih =>
    intro r mem
    rcases List.mem_cons.mp mem with rfl | m
    · generalize eq : r.2 = b at step ⊢
      cases step with
      | idle => exact Or.inl rfl
      | failed => exact Or.inl rfl
      | reveal _ sk => exact Or.inr ⟨sk,rfl⟩
      | sign _ op => exact Or.inr ⟨op.output,rfl⟩
    exact ih _ m

private theorem separate {x y a b : Bits} (hx : Encoded x) (hy : Encoded y)
    (eq : ReplayInput.Same (x ++ a) (y ++ b)) : ReplayInput.Same a b := by
  rcases hx with rfl | ⟨u,rfl⟩ <;> rcases hy with rfl | ⟨v,rfl⟩
  · exact (ReplayInput.cons eq).2
  · cases (ReplayInput.cons eq).1
  · cases (ReplayInput.cons eq).1
  exact (ReplayInput.octetList (x := u) (y := v) (ReplayInput.cons eq).2).2

@[expose] public def replies (rs : List Row) (n : Nat) : Bits :=
  (rs.take n).flatMap Prod.snd

@[expose] public def nextMove (rs : List Row) (out : Oracle.Move) (n : Nat) : Oracle.Move :=
  (rs[n]?.map Prod.fst).getD out

private theorem split_reply {x y a b : Bits} (hx : Encoded x) (hy : Encoded y)
    (eq : ReplayInput.Same (x ++ a) (y ++ b)) : x = y ∧ ReplayInput.Same a b := by
  refine ⟨?_,separate hx hy eq⟩
  rcases hx with rfl | ⟨u,rfl⟩ <;> rcases hy with rfl | ⟨v,rfl⟩
  · rfl
  · cases (ReplayInput.cons eq).1
  · cases (ReplayInput.cons eq).1
  rw [(ReplayInput.octetList (x := u) (y := v) (ReplayInput.cons eq).2).1]

public theorem Consistent.next {m n : Oracle.Move}
    (h : Consistent (m = n) rs ts) (left : Framed rs) (right : Framed ts)
    (same : ReplayInput.Same (replies rs i) (replies ts i)) :
    nextMove rs m i = nextMove ts n i := by
  induction h generalizing i with
  | nil done => simp [nextMove,done]
  | @cons x y xs ys first _ ih =>
    cases i with
    | zero => exact first
    | succ i =>
      have eq : ReplayInput.Same (x.2 ++ replies xs i) (y.2 ++ replies ys i) := by
        simpa only [replies,List.take_succ_cons,List.flatMap_cons] using same
      obtain ⟨ok,tail⟩ := split_reply (left _ List.mem_cons_self) (right _ List.mem_cons_self) eq
      exact ih ok (fun _ m => left _ (List.mem_cons_of_mem _ m))
        (fun _ m => right _ (List.mem_cons_of_mem _ m)) tail

public theorem tape_input {d : Deployment Ω S} {en : Enrollment Ω} {u v : Ω} {x y : Bits}
    (reg : Registered d en) (hu : d.law.support u) (hv : d.law.support v)
    (same : ReplayInput.Same (initialBits (d.publicInput u) ++ x)
      (initialBits (d.publicInput v) ++ y)) :
    d.publicInput u = d.publicInput v ∧ ReplayInput.Same x y :=
  ReplayInput.initial (at_index (reg.handles u hu).1) (at_index (reg.handles v hv).1) same

end TlsAuthentication.Foundations.Signatures.Order
