module

public import TlsAuthentication.Foundations.GenFullInitDraw
public import TlsAuthentication.Foundations.GenMeterSetup
import all TlsAuthentication.Foundations.GenMeterSetupAnchors
import all TlsAuthentication.Foundations.SetupErasure
import all TlsAuthentication.Foundations.Meter
import all tls.Random
import all EcBinary
import all HostComp
import all Partial

/-!
# Population through the setup draws for arbitrary trust anchors

A failed draw leaves the generator unchanged. A successful one preserves
all three slots, including on the search and blinding paths. The meter
records the work, with no restriction on either counter value.
-/

namespace TlsAuthentication.Foundations.Generator.Machine
open Targets Spec Spec.TlsConn

attribute [local irreducible] Rng.draw

public theorem setup_draw_failed {env : Env} {g : Rng} {src : RandomSource} {n : Nat}
    {a : Answers} {i j : HostOp → Nat} (fee : Nat)
    (failed : (g.draw env src n).run.runFrom a i = (none,j)) :
    ((Meter.draw env src n).run (g,fee)).run.runFrom a i =
      (.done (none,g,fee+1+n),j) :=
  SetupProof.counted fee failed

namespace FullSetup

variable {α β : Type} {env : Env}

private def Keeps (p : SetupProof.Action α) : Prop :=
  ∀ {host : Answers} {c e : HostOp → Nat} {g h : Rng} {v : α} {fee final : Nat},
    (p.run (g,fee)).run.runFrom host c = (.done (v,h,final),e) →
    Populated g → Populated h

private theorem ret (v : α) : Keeps (pure v) := by
  intro host c e g h out fee final eq
  change (Spec.Partial.done (v,g,fee),c) = (Spec.Partial.done (out,h,final),e) at eq
  cases eq
  exact id

private theorem bind {p : SetupProof.Action α} {f : α → SetupProof.Action β}
    (left : Keeps p) (right : ∀ v, Keeps (f v)) : Keeps (p >>= f) := by
  intro host c e g h out fee final eq full
  obtain ⟨⟨v,mid,k⟩,d,first,last⟩ := Meter.split_done (x := p.run (g,fee))
    (f := fun (v,s) => (f v).run s) eq
  exact right v last (left first full)

private theorem draw (env : Env) (src : RandomSource) (n : Nat) :
    Keeps (Meter.draw env src n) := by
  intro host c e g h result fee final eq full
  cases raw : (g.draw env src n).run.runFrom host c with
  | mk value out =>
    cases value with
    | none =>
      rw [setup_draw_failed fee raw] at eq
      cases eq
      exact full
    | some pair =>
      obtain ⟨data,next⟩ := pair
      rw [SetupProof.counted fee raw] at eq
      cases eq
      exact populated_draw full raw

private theorem blind (env : Env) (curve : EcBinary.BinaryCurve) (fuel : Nat) :
    Keeps (EcBinary.decodeDraws.blinding (Meter.draw env .privateDrbg)
      (fun {_} _ => Spec.loops) curve fuel) := by
  induction fuel with
  | zero =>
    rw [EcBinary.decodeDraws.blinding]
    intro host c e g h v fee final eq
    cases eq
  | succ n ih =>
    rw [EcBinary.decodeDraws.blinding]
    apply bind (draw _ _ _)
    rintro (_ | bytes)
    · exact ret _
    dsimp only
    split
    · exact ih
    · exact ret _

private theorem search (env : Env) (curve : EcBinary.BinaryCurve) (fuel : Nat) :
    Keeps (EcBinary.decodeDraws.search (Meter.draw env .privateDrbg) curve fuel) := by
  induction fuel with
  | zero => rw [EcBinary.decodeDraws.search]; exact ret _
  | succ n ih =>
    rw [EcBinary.decodeDraws.search]
    apply bind (draw _ _ _)
    rintro (_ | bytes)
    · exact ret _
    dsimp only
    split
    · exact ih
    · exact ret _

private theorem decode (env : Env) (curve : EcBinary.BinaryCurve) (bs : Bytes) :
    Keeps (EcBinary.decodeDraws (Meter.draw env .privateDrbg)
      (fun {_} _ => Spec.loops) curve bs) := by
  unfold EcBinary.decodeDraws
  repeat' first | apply search | apply bind (blind _ _ _) | apply ret | dsimp only | split | (intro _)

private theorem anchor (env : Env) (der : Bytes) :
    Keeps (anchorDecodes (Meter.draw env .privateDrbg) (fun {_} _ => Spec.loops) der) := by
  unfold anchorDecodes
  repeat' first | apply decode | apply ret | apply bind | dsimp only | split | (intro _)

private theorem anchors (env : Env) (ders : List Bytes) (a : PUnit) :
    Keeps (forIn ders a fun der _ => do
      anchorDecodes (Meter.draw env .privateDrbg) (fun {_} _ => Spec.loops) der
      pure (ForInStep.yield PUnit.unit)) := by
  induction ders generalizing a with
  | nil => rw [List.forIn_nil]; exact ret _
  | cons d ds ih =>
    rw [List.forIn_cons]
    refine bind (bind (anchor env d) (fun _ => ret _)) ?_
    rintro (stop | again)
    · exact ret _
    · exact ih again

end FullSetup
end TlsAuthentication.Foundations.Generator.Machine
