module

public import TlsAuthentication.Foundations.Randomness

/-!
# Exact finite laws for independent byte tapes

All sample spaces here use the original weighted-list semantics. Products
multiply the weights of atoms, including repeated and zero-weight entries.
The constructions are symbolic and the proofs do not enumerate a large tape.
-/
namespace TlsAuthentication.Witness
open Composition Targets Foundations
open scoped Classical

variable {Ω Ξ : Type}

/-- Push the atoms of a law through a deterministic operation. -/
@[expose] public def push (d : Law Ω) (f : Ω → Ξ) : Law Ξ where
  weights := d.weights.map fun a => (f a.1, a.2)
  positive := by simpa only [List.map_map, Function.comp_def] using d.positive

public theorem push_support (d : Law Ω) (f : Ω → Ξ) (x : Ξ) :
    (push d f).support x ↔ ∃ ω, d.support ω ∧ f ω = x := by
  constructor
  · rintro ⟨n, mem, pos⟩
    obtain ⟨⟨ω,k⟩, hw, eq⟩ := List.mem_map.mp mem
    cases eq
    exact ⟨ω, ⟨k, hw, pos⟩, rfl⟩
  · rintro ⟨ω, ⟨n, mem, pos⟩, rfl⟩
    exact ⟨n, List.mem_map.mpr ⟨(ω,n), mem, rfl⟩, pos⟩

public theorem push_total (d : Law Ω) (f : Ω → Ξ) : (push d f).total = d.total := by
  simp only [Law.total, push, List.map_map, Function.comp_def]

public theorem push_probability (d : Law Ω) (f : Ω → Ξ) (P : Ξ → Prop) :
    (push d f).probability P = d.probability (fun ω => P (f ω)) := by
  simp only [Law.probability, Law.mass, Law.total, push, List.map_map, Function.comp_def]

private theorem mul_sum (n : Nat) (ys : List Ξ) (g : Ξ → Nat) :
    (ys.map fun y => n * g y).sum = n * (ys.map g).sum := by
  induction ys with
  | nil => simp
  | cons y ys ih => simp only [List.map_cons, List.sum_cons, ih, Nat.mul_add]

private theorem product_sum (xs : List Ω) (ys : List Ξ) (f : Ω → Nat) (g : Ξ → Nat) :
    (xs.flatMap fun x => ys.map fun y => f x * g y).sum =
      (xs.map f).sum * (ys.map g).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.flatMap_cons, List.sum_append, ih, mul_sum, List.map_cons,
      List.sum_cons, Nat.add_mul]

/-- Independent sampling from two arbitrary finite laws. -/
@[expose] public def tensor (d : Law Ω) (e : Law Ξ) : Law (Ω × Ξ) where
  weights := d.weights.flatMap fun x => e.weights.map fun y => ((x.1,y.1), x.2*y.2)
  positive := by
    simp only [List.map_flatMap, List.map_map, Function.comp_def]
    rw [product_sum _ _ Prod.snd Prod.snd]
    exact Nat.mul_pos d.positive e.positive

public theorem tensor_support (d : Law Ω) (e : Law Ξ) (x : Ω × Ξ) :
    (tensor d e).support x ↔ d.support x.1 ∧ e.support x.2 := by
  constructor
  · rintro ⟨n, mem, pos⟩
    obtain ⟨⟨a,k⟩, ha, mem⟩ := List.mem_flatMap.mp mem
    obtain ⟨⟨b,l⟩, hb, eq⟩ := List.mem_map.mp mem
    cases eq
    exact ⟨⟨k, ha, Nat.pos_of_mul_pos_right pos⟩, ⟨l, hb, Nat.pos_of_mul_pos_left pos⟩⟩
  · rintro ⟨⟨k, ha, pos⟩, ⟨l, hb, pos'⟩⟩
    exact ⟨k*l, List.mem_flatMap.mpr ⟨(x.1,k), ha,
      List.mem_map.mpr ⟨(x.2,l), hb, rfl⟩⟩, Nat.mul_pos pos pos'⟩

public theorem tensor_total (d : Law Ω) (e : Law Ξ) :
    (tensor d e).total = d.total * e.total := by
  simp only [Law.total, tensor, List.map_flatMap, List.map_map, Function.comp_def]
  exact product_sum d.weights e.weights Prod.snd Prod.snd

private theorem rectangle_mass (d : Law Ω) (e : Law Ξ) (P : Ω → Prop) (Q : Ξ → Prop) :
    (tensor d e).mass (fun x => P x.1 ∧ Q x.2) = d.mass P * e.mass Q := by
  simp only [Law.mass, tensor, List.map_flatMap, List.map_map, Function.comp_def]
  rw [← product_sum]
  apply congrArg List.sum
  apply congrArg (fun k => List.flatMap k d.weights)
  funext x
  apply List.map_congr_left
  intro y _
  by_cases a : P x.1 <;> by_cases b : Q y.1 <;> simp [a,b]

/-- The product law factors the joint probability, without conditioning
on an event that could have probability zero. -/
public theorem tensor_probability (d : Law Ω) (e : Law Ξ) (P : Ω → Prop) (Q : Ξ → Prop) :
    (tensor d e).probability (fun x => P x.1 ∧ Q x.2) = d.probability P * e.probability Q := by
  rw [Law.probability, rectangle_mass, tensor_total, Rat.natCast_mul, Rat.natCast_mul,
    Law.probability, Law.probability, Rat.div_def, Rat.div_def, Rat.div_def, Rat.inv_mul_rev]
  rw [Rat.mul_assoc (d.mass P : Rat) (d.total : Rat)⁻¹,
    Rat.mul_comm (d.total : Rat)⁻¹, ← Rat.mul_assoc, ← Rat.mul_assoc,
    Rat.mul_assoc (d.mass P : Rat) (e.mass Q : Rat)]

public theorem tensor_left (d : Law Ω) (e : Law Ξ) (P : Ω → Prop) :
    (tensor d e).probability (fun x => P x.1) = d.probability P := by
  simpa only [and_true, Law.probability_true, Rat.mul_one] using
    tensor_probability d e P (fun _ => True)

public theorem tensor_right (d : Law Ω) (e : Law Ξ) (Q : Ξ → Prop) :
    (tensor d e).probability (fun x => Q x.2) = e.probability Q := by
  simpa only [true_and, Law.probability_true, Rat.one_mul] using
    tensor_probability d e (fun _ => True) Q

/-- One atom of weight one for each element of a nonempty finite interval. -/
@[expose] public def indices (n : Nat) (hn : 0 < n) : Law (Fin n) where
  weights := (List.finRange n).map fun i => (i, 1)
  positive := by
    simpa only [List.map_map, Function.comp_def, List.map_const', List.sum_replicate_nat,
      List.length_finRange, Nat.mul_one] using hn

public theorem indices_support {n : Nat} (hn : 0 < n) (i : Fin n) :
    (indices n hn).support i :=
  ⟨1, List.mem_map.mpr ⟨i, List.mem_finRange i, rfl⟩, Nat.zero_lt_one⟩

private theorem singleton_sum {n : Nat} (i : Fin n) (L : List (Fin n)) :
    (L.map fun j => if j = i then 1 else 0).sum = L.count i := by
  induction L with
  | nil => rfl
  | cons j L ih =>
    rw [List.map_cons, List.sum_cons, List.count_cons, ih]
    by_cases h : j = i <;> simp [h, Nat.add_comm]

public theorem indices_total {n : Nat} (hn : 0 < n) : (indices n hn).total = n := by
  simp only [Law.total, indices, List.map_map, Function.comp_def, List.map_const',
    List.sum_replicate_nat, List.length_finRange, Nat.mul_one]

public theorem indices_probability {n : Nat} (hn : 0 < n) (i : Fin n) :
    (indices n hn).probability (fun j => j = i) * n = 1 := by
  have one : (indices n hn).mass (fun j => j = i) = 1 := by
    simp only [Law.mass, indices, List.map_map, Function.comp_def]
    change ((List.finRange n).map fun j => if j = i then 1 else 0).sum = 1
    rw [singleton_sum, (List.nodup_finRange n).count, ite_eq_left (List.mem_finRange i)]
  have nz := (Rat.lt_iff_le_and_ne.mp (Rat.natCast_pos.mpr hn)).2.symm
  rw [Law.probability, one, indices_total, Rat.div_mul_cancel nz]
  rfl

@[expose] public def toByte (i : Fin 256) := UInt8.ofNatLT i.val i.isLt

private theorem byte_iff (i : Fin 256) (b : UInt8) :
    toByte i = b ↔ i = (⟨b.toNat, b.toNat_lt⟩ : Fin 256) := by
  constructor
  · intro eq
    subst b
    apply Fin.ext
    rfl
  · intro eq
    subst i
    exact UInt8.ofNatLT_toNat b

/-- Each step independently prepends one octet to the sampled tail. -/
@[expose] public def bytes : Nat → Law Bytes
  | 0 => ⟨[([],1)], by decide⟩
  | n+1 => push (tensor (indices 256 (by decide)) (bytes n)) (fun x => toByte x.1 :: x.2)

public theorem bytes_total (n : Nat) : (bytes n).total = 256^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [bytes, push_total, tensor_total, indices_total, ih, Nat.pow_succ, Nat.mul_comm]

public theorem bytes_support (n : Nat) (bs : Bytes) :
    (bytes n).support bs ↔ bs.length = n := by
  induction n generalizing bs with
  | zero =>
    constructor
    · rintro ⟨k, mem, _⟩
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (List.mem_singleton.mp mem)
      rfl
    · intro len
      have eq := List.eq_nil_of_length_eq_zero len
      subst bs
      exact ⟨1, List.mem_singleton.mpr rfl, Nat.zero_lt_one⟩
  | succ n ih =>
    rw [bytes, push_support]
    cases bs with
    | nil => simp
    | cons b bs =>
      rw [List.length_cons, Nat.succ_inj, ← ih]
      constructor
      · rintro ⟨⟨i,tail⟩, h, eq⟩
        cases eq
        exact ((tensor_support _ _ _).mp h).2
      · intro h
        exact ⟨(⟨b.toNat, b.toNat_lt⟩,bs), (tensor_support _ _ _).mpr
          ⟨indices_support _ _,h⟩, congrArg (· :: bs) (UInt8.ofNatLT_toNat b)⟩

public theorem bytes_uniform (n : Nat) : Oracle.Uniform (bytes n) id n := by
  refine ⟨fun bs h => (bytes_support n bs).mp h, ?_⟩
  induction n with
  | zero =>
    intro bs len
    have eq := List.eq_nil_of_length_eq_zero len
    subst bs
    rw [(bytes 0).probability_congr (P := fun x => id x = []) (Q := fun _ => True) (fun ω hw =>
      iff_true_intro (List.eq_nil_of_length_eq_zero ((bytes_support _ _).mp hw))),
      Law.probability_true, Rat.pow_zero, Rat.mul_one]
  | succ n ih =>
    intro bs len
    cases bs with
    | nil => contradiction
    | cons b bs =>
      have ind := ih bs (Nat.succ.inj len)
      let i : Fin 256 := ⟨b.toNat, b.toNat_lt⟩
      rw [bytes, push_probability]
      have eq : (fun x : Fin 256 × Bytes => id (toByte x.1 :: x.2) = b :: bs) =
          (fun x => x.1 = i ∧ id x.2 = bs) := by
        funext x
        simp only [id, List.cons.injEq, byte_iff, i]
      rw [eq, tensor_probability (P := fun j => j = i) (Q := fun ys => id ys = bs),
        Rat.pow_succ, Rat.mul_assoc, ← Rat.mul_assoc _ ((256:Rat)^n), ind, Rat.one_mul]
      exact indices_probability _ i

/-- Add independent bytes without resampling or discarding any base atom. -/
@[expose] public def extend (d : Law Ω) (n : Nat) : Law (Ω × Bytes) :=
  tensor d (bytes n)

public theorem extend_support (d : Law Ω) (n : Nat) (x : Ω × Bytes) :
    (extend d n).support x ↔ d.support x.1 ∧ x.2.length = n := by
  rw [extend, tensor_support, bytes_support]

/-- Witness the independent extension quantified over in the generator game. -/
public theorem product (d : Law Ω) (n : Nat) :
    Generator.Product d (extend d n) Prod.fst Prod.snd n := by
  refine ⟨⟨fun x h => ((extend_support _ _ _).mp h).2, ?_⟩, tensor_left _ _, ?_⟩
  · intro bs len
    rw [extend, tensor_right (Q := fun x => x = bs)]
    exact (bytes_uniform n).2 bs len
  · intro E bs len
    rw [extend, tensor_probability _ _ E (fun x => x = bs), Rat.mul_assoc]
    have eq : (bytes n).probability (fun x => x = bs) * (256:Rat)^n = 1 :=
      (bytes_uniform n).2 bs len
    rw [eq, Rat.mul_one]

private theorem pow_append (m n : Nat) :
    (256:Rat)^(m+n) = (256:Rat)^n * (256:Rat)^m := by
  rw [Rat.mul_comm]
  induction n with
  | zero => rw [Nat.add_zero, Rat.pow_zero, Rat.mul_one]
  | succ n ih => rw [← Nat.add_assoc, Rat.pow_succ, ih, Rat.pow_succ _ n, Rat.mul_assoc]

/-- A uniform prefix and independent fresh suffix jointly give a uniform tape. -/
public theorem extend_uniform {d : Law Ω} {f : Ω → Bytes} {m : Nat}
    (h : Oracle.Uniform d f m) (n : Nat) :
    Oracle.Uniform (extend d n) (fun x => f x.1 ++ x.2) (m+n) := by
  constructor
  · intro x hw
    obtain ⟨ha,hb⟩ := (extend_support _ _ _).mp hw
    rw [List.length_append, h.1 _ ha, hb]
  · intro bs len
    have split := (extend d n).probability_congr (P := fun x => f x.1 ++ x.2 = bs)
      (Q := fun x => f x.1 = bs.take m ∧ x.2 = bs.drop m) (by
        intro x hw
        have plen := h.1 _ ((extend_support _ _ _).mp hw).1
        constructor
        · intro heq
          rw [← heq, ← plen, List.take_left, List.drop_left]
          exact ⟨rfl, rfl⟩
        · rintro ⟨left,right⟩
          rw [left, right, List.take_append_drop])
    rw [split, pow_append, ← Rat.mul_assoc, (product d n).2.2 (fun ω => f ω = bs.take m)
      (bs.drop m) (by rw [List.length_drop, len]; omega)]
    exact h.2 _ (by rw [List.length_take, len]; omega)

public theorem concat_uniform (m n : Nat) :
    Oracle.Uniform (extend (bytes m) n) (fun w => w.1 ++ w.2) (m+n) :=
  extend_uniform (bytes_uniform m) n

/-- The original tape remains uniform on an independently extended law. -/
public theorem uniform_fst {d : Law Ω} {f : Ω → Bytes} {m : Nat}
    (h : Oracle.Uniform d f m) (e : Law Ξ) :
    Oracle.Uniform (tensor d e) (fun x => f x.1) m := by
  constructor
  · exact fun x hw => h.1 _ ((tensor_support d e x).mp hw).1
  · intro bs len
    rw [tensor_left d e (fun ω => f ω = bs)]
    exact h.2 bs len

/-- It is enough to identify the intended byte projection on positive atoms. -/
public theorem uniform_congr {d : Law Ω} {f g : Ω → Bytes} {m : Nat}
    (h : Oracle.Uniform d f m) (same : ∀ ω, d.support ω → f ω = g ω) :
    Oracle.Uniform d g m := by
  constructor
  · intro ω hw
    rw [← same ω hw]
    exact h.1 ω hw
  · intro bs len
    rw [d.probability_congr (P := fun ω => g ω = bs) (Q := fun ω => f ω = bs)
      (by intro ω hw; rw [same ω hw])]
    exact h.2 bs len

end TlsAuthentication.Witness
