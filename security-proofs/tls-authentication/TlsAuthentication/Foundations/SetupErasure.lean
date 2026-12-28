module

public import TlsAuthentication.Foundations.Meter
import all TlsAuthentication.Witness.SetupMeter
import all TlsAuthentication.Witness.HostUse
import all tls.Random
import all EcBinary
import all Init.Data.Range.Basic
import all HostComp
import all Partial

/-!
# Erasing the setup meter for arbitrary configurations

The counter affects neither the branch nor the host. This includes
variable-length sequences of draws during trust-anchor decoding. Only
a completed setup is required. No termination or fixed charge is
postulated for an arbitrary anchor.
-/

namespace TlsAuthentication.Foundations.Meter
open Targets Spec Spec.TlsConn Witness.HostUse

variable {α β : Type}
private abbrev Count := HostOp → Nat
private abbrev Plain := StateT Rng PartialComp
private abbrev Marked := StateT (Rng × Nat) PartialComp

private theorem split_done {x : PartialComp α} {f : α → PartialComp β}
    {a : Answers} {c e : Count} {b : β}
    (h : (x >>= f).run.runFrom a c = (.done b,e)) :
    ∃ u m, x.run.runFrom a c = (.done u,m) ∧ (f u).run.runFrom a m = (.done b,e) := by
  let next : Spec.Partial α → HostComp (Spec.Partial β) := fun
    | .done v => (f v).run
    | .loops => pure .loops
  change (x.run.bind next).runFrom a c = _ at h
  rw [run_bind] at h
  cases eq : x.run.runFrom a c with
  | mk val m =>
    rw [eq] at h
    cases val with
    | loops => cases h
    | done u => exact ⟨u,m,rfl,h⟩

private def Preserves (x : Plain α) (y : Marked α) (lower : Nat := 0) : Prop :=
  ∀ {a : Answers} {c e : Count} {r t : Rng} {v : α},
    (x.run r).run.runFrom a c = (.done (v,t),e) →
    ∀ n, ∃ k, n + lower ≤ k ∧ (y.run (r,n)).run.runFrom a c = (.done (v,t,k),e)

private theorem pure_ok (v : α) : Preserves (pure v) (pure v) := by
  intro a c e r t u h n
  change (Spec.Partial.done (v,r),c) = (Spec.Partial.done (u,t),e) at h
  cases h
  exact ⟨n,Nat.le_refl _,rfl⟩

private theorem join_cost {x : Plain α} {y : Marked α} {f : α → Plain β} {g : α → Marked β}
    {l m : Nat} (start : Preserves x y l) (rest : ∀ u, Preserves (f u) (g u) m) :
    Preserves (x >>= f) (y >>= g) (l+m) := by
  intro a c e r t v h n
  obtain ⟨⟨u,s⟩,d,first,last⟩ := split_done (x := x.run r)
    (f := fun (u,s) => (f u).run s) h
  obtain ⟨j,hj,left⟩ := start first n
  obtain ⟨k,hk,right⟩ := rest u last j
  refine ⟨k,by omega,?_⟩
  exact (bind_done (fun (u,s) => (g u).run s) left).trans right

private theorem join {x : Plain α} {y : Marked α} {f : α → Plain β} {g : α → Marked β}
    (start : Preserves x y) (rest : ∀ u, Preserves (f u) (g u)) :
    Preserves (x >>= f) (y >>= g) := join_cost start rest

private theorem fixed {x : Plain α} {y : Marked α} {u : α} {m : Nat}
    (sync : Witness.HostUse.Sync x y u m) : Preserves x y m := by
  intro a c e r t v h n
  obtain ⟨s,d,p,q⟩ := sync r n a c
  rw [p] at h
  obtain ⟨same,rfl⟩ := Prod.mk.inj h
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Spec.Partial.done.inj same)
  exact ⟨n+m,Nat.le_refl _,q⟩

private theorem draw_ok (env : Env) (src : RandomSource) (n : Nat) :
    Preserves (drawForSetup env src n) (draw env src n) := by
  intro a c e r t v h base
  generalize eq : (r.draw env src n).run.runFrom a c = raw
  obtain ⟨answer,d⟩ := raw
  let next : Option (Bytes × Rng) → PartialComp (Option Bytes × Rng) := fun
    | some (bs,g) => pure (some bs,g)
    | none => pure (none,r)
  let counted : Option (Bytes × Rng) → PartialComp (Option Bytes × Rng × Nat) := fun
    | some (bs,g) => pure (some bs,g,base+1+n)
    | none => pure (none,r,base+1+n)
  have before := (bind_done next (lift_done eq)).symm.trans h
  refine ⟨base+1+n,by omega,(bind_done counted (lift_done eq)).trans ?_⟩
  cases answer with
  | none =>
    change (Spec.Partial.done (none,r),d) = _ at before
    cases before
    rfl
  | some pair =>
    obtain ⟨bs,g⟩ := pair
    change (Spec.Partial.done (some bs,g),d) = _ at before
    cases before
    rfl

private theorem blind_ok (env : Env) (c : EcBinary.BinaryCurve) (fuel : Nat) :
    Preserves (EcBinary.decodeDraws.blinding (drawForSetup env .privateDrbg)
      (fun {_} _ => Spec.loops) c fuel)
      (EcBinary.decodeDraws.blinding (draw env .privateDrbg) (fun {_} _ => Spec.loops) c fuel) := by
  induction fuel with
  | zero =>
    rw [EcBinary.decodeDraws.blinding,EcBinary.decodeDraws.blinding]
    intro a s e r t v h
    cases h
  | succ n ih =>
    rw [EcBinary.decodeDraws.blinding,EcBinary.decodeDraws.blinding]
    apply join (draw_ok _ _ _)
    rintro (_ | bs)
    · exact pure_ok _
    · dsimp only
      split
      · exact ih
      · exact pure_ok _

private theorem search_ok (env : Env) (c : EcBinary.BinaryCurve) (fuel : Nat) :
    Preserves (EcBinary.decodeDraws.search (drawForSetup env .privateDrbg) c fuel)
      (EcBinary.decodeDraws.search (draw env .privateDrbg) c fuel) := by
  induction fuel with
  | zero => rw [EcBinary.decodeDraws.search,EcBinary.decodeDraws.search]; exact pure_ok _
  | succ n ih =>
    rw [EcBinary.decodeDraws.search,EcBinary.decodeDraws.search]
    apply join (draw_ok _ _ _)
    rintro (_ | bs)
    · exact pure_ok _
    · dsimp only
      split
      · exact ih
      · exact pure_ok _

private theorem decode_ok (env : Env) (c : EcBinary.BinaryCurve) (bs : Bytes) :
    Preserves (EcBinary.decodeDraws (drawForSetup env .privateDrbg)
      (fun {_} _ => Spec.loops) c bs)
      (EcBinary.decodeDraws (draw env .privateDrbg) (fun {_} _ => Spec.loops) c bs) := by
  unfold EcBinary.decodeDraws
  repeat' first | apply search_ok | apply join (blind_ok _ _ _) | apply pure_ok | dsimp only | split | (intro _)

private theorem anchor_ok (env : Env) (der : Bytes) :
    Preserves (anchorDecodes (drawForSetup env .privateDrbg) (fun {_} _ => Spec.loops) der)
      (anchorDecodes (draw env .privateDrbg) (fun {_} _ => Spec.loops) der) := by
  unfold anchorDecodes
  repeat' first | apply decode_ok | apply pure_ok | apply join | dsimp only | split | (intro _)

private theorem anchors_ok (env : Env) (ders : List Bytes) (a : PUnit) :
    Preserves (forIn ders a fun der _ => do
        anchorDecodes (drawForSetup env .privateDrbg) (fun {_} _ => Spec.loops) der
        pure (ForInStep.yield PUnit.unit))
      (forIn ders a fun der _ => do
        anchorDecodes (draw env .privateDrbg) (fun {_} _ => Spec.loops) der
        pure (ForInStep.yield PUnit.unit)) := by
  induction ders generalizing a with
  | nil => rw [List.forIn_nil,List.forIn_nil]; exact pure_ok _
  | cons d ds ih =>
    rw [List.forIn_cons,List.forIn_cons]
    refine join (join (anchor_ok _ _) (fun _ => pure_ok _)) ?_
    rintro (stop | next)
    · exact pure_ok _
    · exact ih next

private theorem finish_ok {p : Plain Unit} {q : Marked Unit} (ans : Answers) {rng : Rng}
    (ok : Preserves p q 116)
    (done : (p.run Rng.empty >>= fun x => pure x.2).run.run ans = .done rng) :
    ∃ charge, 116 ≤ charge ∧ (q.run (Rng.empty,0) >>= fun x => pure x.2).run.run ans =
      .done (rng,charge) := by
  let c := ((p.run Rng.empty >>= fun x => pure x.2).run.runFrom ans (fun _ => 0)).2
  obtain ⟨⟨_,g⟩,m,first,last⟩ := split_done (x := p.run Rng.empty)
    (f := fun x => pure x.2) (a := ans) (c := fun _ => 0) (e := c) (b := rng)
    (Prod.ext done rfl)
  change (Spec.Partial.done g,m) = (Spec.Partial.done rng,c) at last
  have same := Spec.Partial.done.inj (Prod.mk.inj last).1
  subst g
  obtain ⟨k,bound,meter⟩ := ok first 0
  refine ⟨k,bound,?_⟩
  have finish := bind_done (β := Rng × Nat) (fun x => pure x.2) meter
  exact congrArg Prod.fst finish

public theorem setup_erasure (env : Env) (cfg : Config) (ans : Answers) {rng : Rng}
    (done : (Rng.setup env cfg).run.run ans = .done rng) :
    ∃ charge, 116 ≤ charge ∧ (setupDraws env cfg).run.run ans = .done (rng,charge) := by
  let p : Plain Unit := do
    discard (drawForSetup env .publicDrbg 16)
    for _ in [:3] do discard (drawForSetup env .privateDrbg 32)
    for der in cfg.anchors do
      anchorDecodes (drawForSetup env .privateDrbg) (fun {_} _ => Spec.loops) der
  let q : Marked Unit := do
    discard (draw env .publicDrbg 16)
    for _ in [:3] do discard (draw env .privateDrbg 32)
    for der in cfg.anchors do
      anchorDecodes (draw env .privateDrbg) (fun {_} _ => Spec.loops) der
  have ok : Preserves p q 116 := by
    unfold p q
    refine join_cost (l := 17) (m := 99) (fixed (sync_draw env .publicDrbg 16)) ?_
    intro _
    refine join_cost (l := 99) (m := 0) (fixed (sync_three env)) ?_
    intro _
    exact join (anchors_ok env cfg.anchors PUnit.unit) (fun _ => pure_ok ())
  unfold Rng.setup at done
  unfold setupDraws
  exact finish_ok ans ok done

end TlsAuthentication.Foundations.Meter
