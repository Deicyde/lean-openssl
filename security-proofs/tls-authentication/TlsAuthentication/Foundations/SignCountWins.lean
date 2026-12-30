module

public import TlsAuthentication.Foundations.SignCountResidual
import all TlsAuthentication.Foundations.SignOrderBlocks
import TlsAuthentication.Witness.Dispersion

/-!
# Exact winning probability from the original signing experiment

Count each supported pair of enrollment seed and signing tapes once.
The uniform sampler gives every pair the same mass. The public input
and the signing game agree across all representatives of that pair.
-/

namespace TlsAuthentication.Foundations.Signatures.TapeCount
open Targets Composition Witness

variable {Ω S : Type} {d : Deployment Ω S} {plan : ServicePlan S} {en : Enrollment Ω}

/-- The number of pairs in the signing experiment, as a rational. -/
@[expose] public def scale (plan : ServicePlan S) (en : Enrollment Ω) : Rat :=
  (256 : Rat) ^ (en.width + plan.slots * en.signWidth)

public theorem scale_pos (plan : ServicePlan S) (en : Enrollment Ω) : 0 < scale plan en :=
  Rat.pow_pos (by decide : (0 : Rat) < 256)

@[expose] public def pair (d : Deployment Ω S) (plan : ServicePlan S) (en : Enrollment Ω)
    (u : Ω) : Bytes × List Bytes := (en.seed u,signingTapes d plan u)

/-- Successful seed and signing tape pairs, independent of the network
experiment, host grid or chosen attacker. -/
public noncomputable def winCount (d : Deployment Ω S) (plan : ServicePlan S)
    (en : Enrollment Ω) (p : Oracle.Player) : Nat :=
  (ServiceMass.hits d.law (pair d plan en) (Wins d plan p)).length

private theorem left_uniform {law : Law Ω} {f g : Ω → Bytes} {k n : Nat}
    (joint : Oracle.Uniform law (fun u => f u ++ g u) (k+n))
    (width : ∀ u, law.support u → (f u).length = k) :
    Oracle.Uniform law f k := by
  refine ⟨width,?_⟩
  intro bs len
  have eq := uniform_probability joint (concat_uniform k n) (fun xs => xs.take k = bs)
  have transfer : law.probability (fun u => f u = bs) =
      (tensor (bytes k) (bytes n)).probability (fun x => x.1 = bs) := by
    refine Eq.trans ?_ (eq.trans ?_)
    · apply Law.probability_congr
      intro u hu
      rw [← width u hu,List.take_left]
    apply Law.probability_congr
    intro x hx
    have size := (bytes_support _ _).mp ((tensor_support _ _ _).mp hx).1
    rw [← size,List.take_left]
  rw [transfer,tensor_left _ _ (fun x => x = bs)]
  exact (bytes_uniform k).2 bs len

/-- Joint point mass of a supported seed and its signing blocks. -/
public theorem pair_mass (coins : IndependentCoins d plan en) {u : Ω} (hu : d.law.support u) :
    d.law.probability (fun v => pair d plan en v = pair d plan en u) * scale plan en = 1 := by
  let code := fun v => en.seed v ++ (signingTapes d plan v).flatten
  have width (v : Ω) (hv : d.law.support v) : (code v).length =
      en.width + plan.slots * en.signWidth := by
    unfold code
    rw [List.length_append,coins.seedLength v hv,
      (signing_blocks coins v hv).size]
  have joint := left_uniform (f := code) (g := ephemeralTape d plan)
    (n := plan.slots * 96) (regrouped coins) width
  have eq := d.law.probability_congr (P := fun v => pair d plan en v = pair d plan en u)
    (Q := fun v => code v = code u) (by
      intro v hv
      simp only [pair,Prod.mk.injEq,code]
      constructor
      · rintro ⟨seed,xs⟩
        rw [seed,xs]
      intro same
      obtain ⟨seed,flat⟩ := List.append_inj same
        ((coins.seedLength v hv).trans (coins.seedLength u hu).symm)
      exact ⟨seed,(signing_blocks coins v hv).join_injective (signing_blocks coins u hu) flat⟩)
  rw [eq]
  exact joint.2 _ (width u hu)

private theorem list_mass (coins : IndependentCoins d plan en)
    (xs : List (Bytes × List Bytes)) (nd : xs.Nodup)
    (present : ∀ x ∈ xs, ∃ u, d.law.support u ∧ pair d plan en u = x) :
    d.law.probability (fun u => pair d plan en u ∈ xs) * scale plan en = (xs.length : Rat) := by
  induction xs with
  | nil =>
    simp only [List.not_mem_nil,d.law.probability_false,Rat.zero_mul]
    rfl
  | cons x xs ih =>
    obtain ⟨nx,nd⟩ := List.nodup_cons.mp nd
    have tail := ih nd (fun _ h => present _ (List.mem_cons_of_mem _ h))
    obtain ⟨u,hu,rfl⟩ := present x List.mem_cons_self
    let event := fun v => pair d plan en v ∈ pair d plan en u :: xs
    let head := fun v => pair d plan en v = pair d plan en u
    have yes := d.law.probability_congr (P := fun v => head v ∧ event v) (Q := head)
      (fun _ _ => ⟨And.left,fun h => ⟨h,List.mem_cons.mpr (.inl h)⟩⟩)
    have no := d.law.probability_congr (P := fun v => ¬ head v ∧ event v)
      (Q := fun v => pair d plan en v ∈ xs) (fun _ _ =>
        ⟨fun h => (List.mem_cons.mp h.2).resolve_left h.1,
          fun h => ⟨fun eq => nx (eq ▸ h),List.mem_cons_of_mem _ h⟩⟩)
    have atom : d.law.probability head * scale plan en = 1 := pair_mass coins hu
    change d.law.probability event * scale plan en = _
    rw [d.law.probability_split event head,yes,no,Rat.add_mul,atom,tail,
      List.length_cons,Rat.natCast_add,Rat.add_comm]
    rfl

public theorem wins_scaled (reg : Registered d en) (coins : IndependentCoins d plan en)
    (p : Oracle.Player) :
    d.law.probability (Wins d plan p) * scale plan en = (winCount d plan en p : Rat) := by
  let xs := ServiceMass.hits d.law (pair d plan en) (Wins d plan p)
  have eq := d.law.probability_congr (P := Wins d plan p)
    (Q := fun u => pair d plan en u ∈ xs) (by
      intro u hu
      unfold xs
      rw [ServiceMass.mem_hits]
      constructor
      · exact fun win => ⟨u,hu,rfl,win⟩
      rintro ⟨v,hv,same,win⟩
      exact (wins_fixed reg p hv hu same).mp win)
  rw [eq]
  apply list_mass coins xs (ServiceMass.nodup _ _ _)
  intro x hx
  obtain ⟨u,hu,same,_⟩ := (ServiceMass.mem_hits _ _ _ _).mp hx
  exact ⟨u,hu,same⟩

end TlsAuthentication.Foundations.Signatures.TapeCount
