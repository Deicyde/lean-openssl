module

public import TlsAuthentication.Foundations.IndepCoins
import TlsAuthentication.Witness.Dispersion

/-!
# Reordering fixed-width service coins

Interleaving equal-count blocks of widths u and v preserves total length and
is injective on strings of the right widths. Splitting a uniform string
therefore gives independent marginal tapes, including when either width
or the number of slots is zero.
-/

namespace TlsAuthentication.Foundations.IndependentCoins
open Targets Composition Witness

variable {Ω : Type} {law : Law Ω} {k n u v : Nat}

private def weave (u v : Nat) : Nat → Bytes → Bytes → Bytes
  | 0, _, _ => []
  | n + 1, x, y => x.take u ++ (y.take v ++ weave u v n (x.drop u) (y.drop v))

private theorem weave_length {x y : Bytes} (hx : x.length = n * u)
    (hy : y.length = n * v) :
    (weave u v n x y).length = n * (u + v) := by
  induction n generalizing x y with
  | zero => simp [weave]
  | succ n ih =>
    rw [Nat.succ_mul] at hx hy
    have ex : (x.drop u).length = n * u := by rw [List.length_drop, hx, Nat.add_sub_cancel]
    have ey : (y.drop v).length = n * v := by rw [List.length_drop, hy, Nat.add_sub_cancel]
    rw [weave, List.length_append, List.length_append, ih ex ey, List.length_take,
      List.length_take, Nat.succ_mul]
    omega

private theorem weave_inj {x y x' y' : Bytes} (hx : x.length = n * u)
    (hy : y.length = n * v) (hx' : x'.length = n * u) (hy' : y'.length = n * v)
    (eq : weave u v n x y = weave u v n x' y') : x = x' ∧ y = y' := by
  induction n generalizing x y x' y' with
  | zero => simp only [Nat.zero_mul, List.length_eq_zero_iff] at hx hy hx' hy'
            exact ⟨hx.trans hx'.symm, hy.trans hy'.symm⟩
  | succ n ih =>
    rw [Nat.succ_mul] at hx hy hx' hy'
    rw [weave, weave] at eq
    obtain ⟨px, eq⟩ := List.append_inj eq (by rw [List.length_take, List.length_take, hx, hx'])
    obtain ⟨py, eq⟩ := List.append_inj eq (by rw [List.length_take, List.length_take, hy, hy'])
    obtain ⟨sx, sy⟩ := ih (x := x.drop u) (y := y.drop v) (x' := x'.drop u) (y' := y'.drop v)
      (by rw [List.length_drop, hx, Nat.add_sub_cancel])
      (by rw [List.length_drop, hy, Nat.add_sub_cancel])
      (by rw [List.length_drop, hx', Nat.add_sub_cancel])
      (by rw [List.length_drop, hy', Nat.add_sub_cancel]) eq
    constructor
    · exact (List.take_append_drop u x).symm.trans
        (by rw [px, sx, List.take_append_drop])
    · exact (List.take_append_drop v y).symm.trans
        (by rw [py, sy, List.take_append_drop])

private theorem weave_actual (e s : Nat → Bytes) (is : List Nat)
    (widths : ∀ i ∈ is, (e i).length = u ∧ (s i).length = v) :
    (is.flatMap e).length = is.length * u ∧
    (is.map s).flatten.length = is.length * v ∧
    weave u v is.length (is.flatMap e) (is.map s).flatten =
      is.flatMap (fun i => e i ++ s i) := by
  induction is with
  | nil => simp [weave]
  | cons i is ih =>
    obtain ⟨a,b⟩ := widths i List.mem_cons_self
    obtain ⟨ex, sy, eq⟩ := ih fun j hj => widths j (List.mem_cons_of_mem _ hj)
    simp only [List.flatMap_cons, List.map_cons, List.flatten_cons, List.length_cons]
    refine ⟨?_, ?_, ?_⟩
    · rw [List.length_append, a, ex, Nat.succ_mul, Nat.add_comm]
    · rw [List.length_append, b, sy, Nat.succ_mul, Nat.add_comm]
    · rw [weave, List.take_left' a, List.take_left' b, List.drop_left' a,
        List.drop_left' b, eq, List.append_assoc]

/-- Regrouping an interleaved tape into its two columns of slots preserves
the probability of every fixed-length string. -/
private theorem regroup {seed x y : Ω → Bytes}
    (hlen : ∀ ω, law.support ω →
      (seed ω).length = k ∧ (x ω).length = n * u ∧ (y ω).length = n * v)
    (joint : Oracle.Uniform law (fun ω => seed ω ++ weave u v n (x ω) (y ω))
      (k + n * (u + v))) :
    Oracle.Uniform law (fun ω => (seed ω ++ y ω) ++ x ω) (k + n * v + n * u) := by
  constructor
  · intro ω hw
    obtain ⟨a,b,c⟩ := hlen ω hw
    rw [List.length_append, List.length_append, a,b,c]
  intro bs len
  let a := bs.take k
  let b := (bs.drop k).take (n * v)
  let c := (bs.drop k).drop (n * v)
  have ha : a.length = k := by simp only [a, List.length_take]; omega
  have hb : b.length = n * v := by simp only [b, List.length_take, List.length_drop]; omega
  have hc : c.length = n * u := by simp only [c, List.length_drop]; omega
  have hbsc : (a ++ b) ++ c = bs := by simp only [a,b,c,List.append_assoc,List.take_append_drop]
  have same : law.probability (fun ω => (seed ω ++ y ω) ++ x ω = bs) =
      law.probability (fun ω => seed ω ++ weave u v n (x ω) (y ω) = a ++ weave u v n c b) := by
    apply Law.probability_congr
    intro ω hw
    obtain ⟨hs,hx,hy⟩ := hlen ω hw
    constructor
    · intro eq
      obtain ⟨pre, ex⟩ := List.append_inj (eq.trans hbsc.symm)
        (by rw [List.length_append, List.length_append, hs, ha, hy, hb])
      obtain ⟨es, ey⟩ := List.append_inj pre (hs.trans ha.symm)
      rw [es, ex, ey]
    · intro eq
      obtain ⟨es, tails⟩ := List.append_inj eq (hs.trans ha.symm)
      obtain ⟨ex, ey⟩ := weave_inj hx hy hc hb tails
      rw [es, ex, ey, hbsc]
  rw [same, show k + n * v + n * u = k + n * (u + v) by rw [Nat.mul_add]; omega]
  exact joint.2 _ (by rw [List.length_append, ha, weave_length hc hb])

private theorem split_law {a b : Ω → Bytes} (joint : Oracle.Uniform law (fun ω => a ω ++ b ω) (k+n))
    (width : ∀ ω, law.support ω → (a ω).length = k) (P Q : Bytes → Prop) :
    law.probability (fun ω => P (a ω) ∧ Q (b ω)) =
      law.probability (fun ω => P (a ω)) * law.probability (fun ω => Q (b ω)) := by
  have transfer (R : Bytes → Bytes → Prop) :
      law.probability (fun ω => R (a ω) (b ω)) =
        (tensor (bytes k) (bytes n)).probability (fun x => R x.1 x.2) := by
    have eq := uniform_probability joint (concat_uniform k n)
      (fun bs => R (bs.take k) (bs.drop k))
    refine Eq.trans ?_ (eq.trans ?_)
    · apply Law.probability_congr
      intro ω hw
      rw [← width ω hw, List.take_left, List.drop_left]
    · apply Law.probability_congr
      intro x hw
      have len := (bytes_support _ _).mp ((tensor_support _ _ _).mp hw).1
      rw [← len, List.take_left, List.drop_left]
  rw [transfer (fun a b => P a ∧ Q b), transfer (fun a _ => P a),
    transfer (fun _ b => Q b), tensor_probability _ _ P Q, tensor_left _ _ P,
    tensor_right _ _ Q]

private def chunks (v : Nat) : Nat → Bytes → List Bytes
  | 0, _ => []
  | n + 1, bs => bs.take v :: chunks v n (bs.drop v)

private theorem chunks_actual (s : Nat → Bytes) (is : List Nat)
    (width : ∀ i ∈ is, (s i).length = v) :
    chunks v is.length (is.map s).flatten = is.map s := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    have a := width i List.mem_cons_self
    rw [List.map_cons, List.flatten_cons, List.length_cons, chunks, List.take_left' a,
      List.drop_left' a, ih (fun j hj => width j (List.mem_cons_of_mem _ hj))]

/-- Splitting out an ordered list keeps empty signing tapes, including
a full list of empty tapes when the signing width is zero. -/
public theorem columns {seed : Ω → Bytes} {e s : Ω → Nat → Bytes}
    (seedLength : ∀ ω, law.support ω → (seed ω).length = k)
    (widths : ∀ ω, law.support ω → ∀ i, i < n → (e ω i).length = u ∧ (s ω i).length = v)
    (joint : Oracle.Uniform law
      (fun ω => seed ω ++ (List.range n).flatMap (fun i => e ω i ++ s ω i)) (k + n * (u + v)))
    (P : Bytes × List Bytes → Prop) (Q : Bytes → Prop) :
    law.probability (fun ω => P (seed ω, (List.range n).map (s ω)) ∧
      Q ((List.range n).flatMap (e ω))) =
    law.probability (fun ω => P (seed ω, (List.range n).map (s ω))) *
      law.probability (fun ω => Q ((List.range n).flatMap (e ω))) := by
  let x := fun ω => (List.range n).flatMap (e ω)
  let y := fun ω => ((List.range n).map (s ω)).flatten
  have actual (ω : Ω) (hw : law.support ω) :
      (x ω).length = n * u ∧ (y ω).length = n * v ∧
      weave u v n (x ω) (y ω) = (List.range n).flatMap (fun i => e ω i ++ s ω i) := by
    simpa only [List.length_range] using weave_actual (u := u) (v := v) (e ω) (s ω) (List.range n)
      (fun i hi => widths ω hw i (List.mem_range.mp hi))
  have all := regroup (seed := seed) (x := x) (y := y) (k := k) (n := n) (u := u) (v := v)
    (fun ω hw => ⟨seedLength ω hw, (actual ω hw).1, (actual ω hw).2.1⟩)
    (uniform_congr joint (by intro ω hw; rw [(actual ω hw).2.2]))
  let R := fun bs : Bytes => P (bs.take k, chunks v n (bs.drop k))
  have project (ω : Ω) (hw : law.support ω) :
      R (seed ω ++ y ω) ↔ P (seed ω, (List.range n).map (s ω)) := by
    have cl := chunks_actual (v := v) (s ω) (List.range n)
      (fun i hi => (widths ω hw i (List.mem_range.mp hi)).2)
    rw [List.length_range] at cl
    unfold R y
    rw [List.take_left' (seedLength ω hw), List.drop_left' (seedLength ω hw), cl]
  have factor := split_law (a := fun ω => seed ω ++ y ω) (b := x) all (by
    intro ω hw
    rw [List.length_append, seedLength ω hw, (actual ω hw).2.1]) R Q
  refine Eq.trans ?_ (factor.trans ?_)
  · exact law.probability_congr (fun ω hw => and_congr (project ω hw).symm Iff.rfl)
  · rw [law.probability_congr project]

end TlsAuthentication.Foundations.IndependentCoins
