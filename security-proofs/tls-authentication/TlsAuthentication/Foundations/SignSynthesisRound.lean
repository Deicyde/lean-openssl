module

public import TlsAuthentication.Foundations.SignSynthesisPackets
public import TlsAuthentication.Foundations.MoveTable
public import TlsAuthentication.Foundations.CopyMove

/-!
# Synthesizing a single adaptive signing instruction

Row keys are distinct feeds, with exactly the replies available before that
instruction. All field widths are derived from reachable rows. A constant
round can ignore its whole input and needs no gates.
-/

namespace TlsAuthentication.Foundations.Signatures.Order.Synthesis
open Targets Targets.Recorder Composition Experiment Circuit Spec.TlsConn
open scoped Classical

variable {Ω S : Type} (d : Deployment Ω S) (plan : ServicePlan S)
  (q : Resources) (a : d.Attacker) (z : Advice d) (i : Nat)

@[expose] public noncomputable def tape (ω : Ω) : Bits :=
  if Cell d plan (instrument actual) q a z ω then
    match execute (spec d.address) (d.game.sample a ω).input with
    | .done x => feed d plan a ω x i
    | _ => []
  else []

@[expose] public noncomputable def keys : List Bits :=
  Oracle.Packed.keys d.law (tape d plan q a z i) (Cell d plan (instrument actual) q a z)

@[expose] public def peak {A : Type} (xs : List A) (f : A → Nat) : Nat :=
  xs.foldr (fun x n => max (f x) n) 0

private theorem le_peak {A : Type} {x : A} {xs : List A} (h : x ∈ xs) (f : A → Nat) :
    f x ≤ peak xs f := by
  induction xs with
  | nil => contradiction
  | cons a xs ih =>
    change f x ≤ max (f a) (peak xs f)
    rcases List.mem_cons.mp h with rfl | h
    · exact Nat.le_max_left _ _
    exact Nat.le_trans (ih h) (Nat.le_max_right _ _)

@[expose] public def tableCost (xs : List Bits) (out : Bits → Oracle.Move) : Nat :=
  Oracle.Packed.work (peak xs List.length)
    ((peak xs fun b => (out b).index).log2 + 1)
    (peak xs fun b => (out b).left.length) (peak xs fun b => (out b).right.length) xs.length

@[expose] public def Fixed (xs : List Bits) (out : Bits → Oracle.Move) (m : Oracle.Move) : Prop :=
  m.tag < 8 ∧ ∀ b ∈ xs, out b = m

@[expose] public def literal (m : Oracle.Move) : Oracle.Instruction :=
  Oracle.CopyMove.instruction (m.index.log2 + 1) m

@[expose] public noncomputable def cost (xs : List Bits) (out : Bits → Oracle.Move) : Nat :=
  if h : ∃ m, Fixed xs out m then (literal h.choose).size else tableCost xs out

@[expose] public noncomputable def roundWork : Nat :=
  cost (keys d plan q a z i) (fun b => policy d plan a z i (wire b))

variable {d plan q a z i} {ω : Ω} {x : Observation} {en : Enrollment Ω}

public theorem tape_eq (i : Nat) (hit : Cell d plan (instrument actual) q a z ω)
    (run : execute (spec d.address) (d.game.sample a ω).input = .done x) :
    tape d plan q a z i ω = feed d plan a ω x i := by
  simp only [tape, ite_eq_left hit, run]

private theorem table {law : Law Ω} {P : Ω → Prop} {input : Ω → Bits}
    {out : Bits → Oracle.Move} (absent : ∀ ω, ¬ P ω → input ω = [])
    (bound : ∀ ω, law.support ω → P ω → Packable (out (input ω)))
    (stable : ∀ b c, wire b = wire c → out b = out c) :
    ∃ op : Oracle.Instruction, op.size ≤ tableCost (Oracle.Packed.keys law input P) out ∧
      ∀ ω, law.support ω → P ω → Oracle.eval op (input ω) = out (input ω) := by
  let xs := Oracle.Packed.keys law input P
  have row (ω) (hw : law.support ω) (hp : P ω) : input ω ∈ xs :=
    (Oracle.Packed.mem_keys _ _ _).mpr ⟨ω,hw,rfl,hp⟩
  obtain ⟨⟨qs,op⟩,⟨zero,work⟩,correct⟩ := Oracle.Packed.select law input P
    (peak xs List.length) ((peak xs fun b => (out b).index).log2 + 1)
    (peak xs fun b => (out b).left.length) (peak xs fun b => (out b).right.length)
    (fun ω => out (input ω))
    (fun ω hw => by
      by_cases hp : P ω
      · exact le_peak (row ω hw hp) List.length
      rw [absent ω hp]
      exact Nat.zero_le _)
    (fun ω hw hp => by
      obtain ⟨tag,l,r⟩ := bound ω hw hp
      have mem := row ω hw hp
      exact ⟨tag,Nat.lt_of_le_of_lt (le_peak mem (fun b => (out b).index))
        (Nat.lt_of_lt_of_le Nat.lt_log2_self (Nat.pow_le_pow_left (by decide : 2 ≤ UInt8.size) _)),
        l,r,le_peak mem (fun b => (out b).left.length),le_peak mem (fun b => (out b).right.length)⟩)
    (fun _ _ _ _ eq _ _ => stable _ _ (funext eq))
  have empty : qs = [] := List.eq_nil_of_length_eq_zero (Nat.eq_zero_of_le_zero zero)
  subst qs
  refine ⟨op,?_,fun ω hw hp => ?_⟩
  · exact Nat.le_trans (Nat.le_add_left _ _) work
  exact congrArg Prod.snd (correct ω hw hp Unit (fun _ _ => ((),[])) ())

public theorem synthesize {law : Law Ω} {P : Ω → Prop} {input : Ω → Bits}
    {out : Bits → Oracle.Move} (absent : ∀ ω, ¬ P ω → input ω = [])
    (bound : ∀ ω, law.support ω → P ω → Packable (out (input ω)))
    (stable : ∀ b c, wire b = wire c → out b = out c) :
    ∃ op : Oracle.Instruction, op.size ≤ cost (Oracle.Packed.keys law input P) out ∧
      ∀ ω, law.support ω → P ω → Oracle.eval op (input ω) = out (input ω) := by
  unfold cost
  split
  · rename_i h
    refine ⟨literal h.choose,Nat.le_refl _,fun ω hw hp => ?_⟩
    rw [h.choose_spec.2 _ ((Oracle.Packed.mem_keys _ _ _).mpr ⟨ω,hw,rfl,hp⟩)]
    exact Oracle.CopyMove.eval _ _ h.choose_spec.1 Nat.lt_log2_self _
  exact table absent bound stable

public theorem round (env : Conditional.Environment d plan en q) (a : d.Attacker)
    (z : Advice d) (i : Nat) :
    ∃ op : Oracle.Instruction, op.size ≤ roundWork d plan q a z i ∧
      ∀ ω, d.law.support ω → Cell d plan (instrument actual) q a z ω →
        ∀ x, execute (spec d.address) (d.game.sample a ω).input = .done x →
        Oracle.eval op (feed d plan a ω x i) = policy d plan a z i (wire (feed d plan a ω x i)) := by
  obtain ⟨op,price,h⟩ := synthesize (law := d.law) (input := tape d plan q a z i)
    (P := Cell d plan (instrument actual) q a z) (out := fun b => policy d plan a z i (wire b))
    (fun ω no => by simp [tape,no])
    (fun ω hw hit => by
      have reach := hit
      obtain ⟨_,_,x,run,_⟩ := hit
      rw [tape_eq i reach run]
      exact policy_packable env hw reach run i)
    (fun b c eq => by rw [eq])
  refine ⟨op,price,fun ω hw hit x run => ?_⟩
  rw [← tape_eq i hit run]
  exact h ω hw hit

end TlsAuthentication.Foundations.Signatures.Order.Synthesis
