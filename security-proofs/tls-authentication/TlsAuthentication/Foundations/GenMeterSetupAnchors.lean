module

public import TlsAuthentication.Foundations.SetupErasure
import all TlsAuthentication.Foundations.SetupErasure
import all TlsAuthentication.Foundations.Meter
import all TlsAuthentication.Witness.SetupMeter
import all tls.Random
import all EcBinary
import all HostComp
import all Partial

/-!
# An invariant through variable-length setup draws

The setup meter charges a request even if the draw fails. Its fee
therefore never decreases. At a bounded final fee every earlier
request is also within budget, including search and blinding loops
during anchor parsing. Divergence cannot yield a completed setup.
-/

namespace TlsAuthentication.Foundations.Generator.Machine.SetupProof
open Targets Spec Spec.TlsConn Witness.HostUse

private abbrev Count := HostOp → Nat
private abbrev Action := StateT (Rng × Nat) PartialComp
variable {α β : Type} {I : Rng → Nat → Prop} {env : Env}

attribute [local irreducible] Rng.draw

private def Next (env : Env) (I : Rng → Nat → Prop) : Prop :=
  ∀ {g : Rng} {fee n : Nat} (src : RandomSource), I g fee → fee + 1 + n ≤ 65536 →
    ∃ bs g', (g.draw env src n).run = .pure (some (bs,g')) ∧ I g' (fee+1+n)

private def Keeps (I : Rng → Nat → Prop) (p : Action α) : Prop :=
  ∀ {host : Answers} {c e : Count} {g g' : Rng} {v : α} {fee final : Nat},
    (p.run (g,fee)).run.runFrom host c = (.done (v,g',final),e) →
    fee ≤ final ∧ (I g fee → final ≤ 65536 → I g' final)

private theorem ret (v : α) : Keeps I (pure v) := by
  intro host c e g g' out fee final h
  change (Spec.Partial.done (v,g,fee),c) = (Spec.Partial.done (out,g',final),e) at h
  cases h
  exact ⟨Nat.le_refl _,fun ok _ => ok⟩

private theorem bind {p : Action α} {f : α → Action β}
    (left : Keeps I p) (right : ∀ v, Keeps I (f v)) :
    Keeps I (p >>= f) := by
  intro host c e g g' out fee final h
  obtain ⟨⟨v,mid,k⟩,d,first,last⟩ := Meter.split_done (x := p.run (g,fee))
    (f := fun (v,s) => (f v).run s) h
  obtain ⟨lo,before⟩ := left first
  obtain ⟨hi,after⟩ := right v last
  exact ⟨Nat.le_trans lo hi,fun ok room =>
    after (before ok (Nat.le_trans hi room)) room⟩

private theorem counted {host : Answers} {c e : Count} {g : Rng} {src : RandomSource}
    {n : Nat} {value : Option (Bytes × Rng)} (fee : Nat)
    (raw : (g.draw env src n).run.runFrom host c = (value,e)) :
    ((Meter.draw env src n).run (g,fee)).run.runFrom host c =
      (.done (value.map Prod.fst,(value.map Prod.snd).getD g,fee+1+n),e) := by
  let finish : Option (Bytes × Rng) → PartialComp (Option Bytes × Rng × Nat) := fun
    | some (data,state) => pure (some data,state,fee+1+n)
    | none => pure (none,g,fee+1+n)
  refine (bind_done finish (lift_done raw)).trans ?_
  cases value with
  | none => rfl
  | some pair => cases pair; rfl

private theorem draw_keeps (next : Next env I) (src : RandomSource) (n : Nat) :
    Keeps I (Meter.draw env src n) := by
  intro host c e g g' result fee final h
  generalize eq : (g.draw env src n).run.runFrom host c = raw
  obtain ⟨value,out⟩ := raw
  rw [counted fee eq] at h
  cases h
  refine ⟨by omega,?_⟩
  intro ok room
  obtain ⟨bs,r,yes,good⟩ := next src ok room
  rw [yes,HostComp.runFrom] at eq
  cases eq
  exact good

private theorem blind (next : Next env I) (curve : EcBinary.BinaryCurve) (fuel : Nat) :
    Keeps I (EcBinary.decodeDraws.blinding (Meter.draw env .privateDrbg)
      (fun {_} _ => Spec.loops) curve fuel) := by
  induction fuel with
  | zero =>
    rw [EcBinary.decodeDraws.blinding]
    intro host c e g g' v fee final h
    cases h
  | succ n ih =>
    rw [EcBinary.decodeDraws.blinding]
    apply bind (draw_keeps next _ _)
    rintro (_ | bytes)
    · exact ret _
    dsimp only
    split
    · exact ih
    · exact ret _

private theorem search (next : Next env I) (curve : EcBinary.BinaryCurve) (fuel : Nat) :
    Keeps I (EcBinary.decodeDraws.search (Meter.draw env .privateDrbg) curve fuel) := by
  induction fuel with
  | zero => rw [EcBinary.decodeDraws.search]; exact ret _
  | succ n ih =>
    rw [EcBinary.decodeDraws.search]
    apply bind (draw_keeps next _ _)
    rintro (_ | bytes)
    · exact ret _
    dsimp only
    split
    · exact ih
    · exact ret _

private theorem decode (next : Next env I) (curve : EcBinary.BinaryCurve) (bs : Bytes) :
    Keeps I (EcBinary.decodeDraws (Meter.draw env .privateDrbg)
      (fun {_} _ => Spec.loops) curve bs) := by
  unfold EcBinary.decodeDraws
  repeat' first | apply search next | apply bind (blind next _ _) | apply ret | dsimp only | split | (intro _)

private theorem anchor (next : Next env I) (der : Bytes) :
    Keeps I (anchorDecodes (Meter.draw env .privateDrbg) (fun {_} _ => Spec.loops) der) := by
  unfold anchorDecodes
  repeat' first | apply decode next | apply ret | apply bind | dsimp only | split | (intro _)

private theorem anchors (next : Next env I) (ders : List Bytes) (a : PUnit) :
    Keeps I (forIn ders a fun der _ => do
      anchorDecodes (Meter.draw env .privateDrbg) (fun {_} _ => Spec.loops) der
      pure (ForInStep.yield PUnit.unit)) := by
  induction ders generalizing a with
  | nil => rw [List.forIn_nil]; exact ret _
  | cons d ds ih =>
    rw [List.forIn_cons]
    refine bind (bind (anchor next d) (fun _ => ret _)) ?_
    rintro (stop | again)
    · exact ret _
    · exact ih again

end TlsAuthentication.Foundations.Generator.Machine.SetupProof
