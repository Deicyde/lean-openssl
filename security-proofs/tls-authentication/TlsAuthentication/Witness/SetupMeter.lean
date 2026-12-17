module

public import TlsAuthentication.Witness.HostUse
public import TlsAuthentication.Foundations.Meter
import all TlsAuthentication.Witness.HostUse
import all tls.Connection
import all tls.Connection.State
import all tls.Random
import all Init.Data.Range.Basic
import all HostComp
import all Partial

/-!
# Exact erasure and charge of setup replay

Synchronize both programs on their actual host responses, including every
failure of a DRBG request. No binary-curve point decoder runs on a decoded
Ed25519 CA key. The meter charges 16 + 3 × 32 output bytes and four requests.
-/
namespace TlsAuthentication.Witness.HostUse
open Targets Foundations Spec.TlsConn
open Spec (HostComp HostOp PartialComp Answers)
open TlsAuthentication.Foundations.Meter (setupDraws draw)

private theorem bind_done {α β : Type} {x : PartialComp α} (f : α → PartialComp β)
    {ans : Answers} {c c' : HostOp → Nat} {a : α}
    (h : x.run.runFrom ans c = (.done a, c')) :
    (x >>= f).run.runFrom ans c = (f a).run.runFrom ans c' := by
  let next : Spec.Partial α → HostComp (Spec.Partial β) := fun
    | .done v => (f v).run
    | .loops => pure .loops
  change (x.run.bind next).runFrom ans c = _
  rw [run_bind, h]

private theorem lift_done {α : Type} {x : HostComp α}
    {ans : Answers} {c c' : HostOp → Nat} {a : α}
    (h : x.runFrom ans c = (a, c')) :
    (liftM x : PartialComp α).run.runFrom ans c = (.done a, c') := by
  change (x.bind fun y => .pure (Spec.Partial.done y)).runFrom ans c = _
  rw [run_bind, h]
  rfl

private abbrev LoggedAction := StateT (Rng × Nat) PartialComp

/-- Both computations finish in the same RNG state, with the same host
counters. The recorded cost is additive in its incoming value. -/
private def Sync {α : Type} (p : Action α) (q : LoggedAction α) (a : α) (cost : Nat) : Prop :=
  ∀ (r : Rng) (b : Nat) (ans : Answers) (c : HostOp → Nat),
    ∃ r' c', (p.run r).run.runFrom ans c = (.done (a, r'), c') ∧
      (q.run (r,b)).run.runFrom ans c = (.done (a, r', b+cost), c')

private theorem sync_pure {α : Type} (a : α) : Sync (pure a) (pure a) a 0 :=
  fun r _ _ c => ⟨r, c, rfl, rfl⟩

private theorem sync_bind {α β : Type} {p : Action α} {q : LoggedAction α}
    {f : α → Action β} {g : α → LoggedAction β} {a : α} {z : β} {m n k : Nat}
    (cost : m + n = k) (h : Sync p q a m) (t : Sync (f a) (g a) z n) :
    Sync (p >>= f) (q >>= g) z k := by
  intro r b ans c
  obtain ⟨r', c', hp, hq⟩ := h r b ans c
  obtain ⟨r'', c'', hf, hg⟩ := t r' (b + m) ans c'
  refine ⟨r'', c'', ?_, ?_⟩
  · exact (bind_done (fun (v, s) => (f v).run s) hp).trans hf
  · rw [Nat.add_assoc, cost] at hg
    exact (bind_done (fun (v, s) => (g v).run s) hq).trans hg

private theorem sync_draw (env : Env) (src : RandomSource) (n : Nat) :
    Sync (discard (drawForSetup env src n)) (discard (draw env src n)) PUnit.unit (1+n) := by
  intro rng b ans c
  generalize he : (rng.draw env src n).run.runFrom ans c = result
  obtain ⟨v, c'⟩ := result
  let r := match v with | none => rng | some (_, next) => next
  let out := v.map Prod.fst
  have h₁ : ((drawForSetup env src n).run rng).run.runFrom ans c =
      (.done (out, r), c') := by
    let next : Option (Bytes × Rng) → PartialComp (Option Bytes × Rng) := fun
      | some (bytes, s) => pure (some bytes, s)
      | none => pure (none, rng)
    refine (bind_done next (lift_done he)).trans ?_
    cases v with
    | none => rfl
    | some p => cases p; rfl
  have h₂ : ((draw env src n).run (rng,b)).run.runFrom ans c =
      (.done (out, r, b+1+n), c') := by
    let next : Option (Bytes × Rng) → PartialComp (Option Bytes × Rng × Nat) := fun
      | some (bytes, s) => pure (some bytes, s, b+1+n)
      | none => pure (none, rng, b+1+n)
    refine (bind_done next (lift_done he)).trans ?_
    cases v with
    | none => rfl
    | some p => cases p; rfl
  refine ⟨r, c', ?_, ?_⟩
  · exact bind_done (fun (_, s) => pure (PUnit.unit, s)) h₁
  · rw [← Nat.add_assoc]
    exact bind_done (fun (_, s) => pure (PUnit.unit, s)) h₂


private theorem sync_three (env : Env) :
    Sync (forIn [:3] PUnit.unit fun _ _ => do
        discard (drawForSetup env .privateDrbg 32)
        pure (ForInStep.yield PUnit.unit))
      (forIn [:3] PUnit.unit fun _ _ => do
        discard (draw env .privateDrbg 32)
        pure (ForInStep.yield PUnit.unit)) PUnit.unit 99 := by
  let f := fun (_ : Nat) (_ : PUnit) => do
    discard (drawForSetup env .privateDrbg 32)
    pure (ForInStep.yield PUnit.unit)
  let g := fun (_ : Nat) (_ : PUnit) => do
    discard (draw env .privateDrbg 32)
    pure (ForInStep.yield PUnit.unit)
  have loop (fuel i : Nat) (left : fuel+i = 3) :
      Sync (Std.Legacy.Range.forIn'.loop [:3] (fun i _ => f i) PUnit.unit i
        (by change (i-0)%1 = 0; omega) (Nat.zero_le _))
        (Std.Legacy.Range.forIn'.loop [:3] (fun i _ => g i) PUnit.unit i
          (by change (i-0)%1 = 0; omega) (Nat.zero_le _)) PUnit.unit (33*fuel) := by
    induction fuel generalizing i with
    | zero =>
      have endRange : ¬i < ([:3] : Std.Legacy.Range).stop := by change ¬i < 3; omega
      rw [Std.Legacy.Range.forIn'.loop.eq_def, dite_eq_right endRange,
        Std.Legacy.Range.forIn'.loop.eq_def, dite_eq_right endRange]
      exact sync_pure _
    | succ n ih =>
      have more : i < ([:3] : Std.Legacy.Range).stop := by change i < 3; omega
      rw [Std.Legacy.Range.forIn'.loop.eq_def, dite_eq_left more]
      have step : Sync (f i PUnit.unit) (g i PUnit.unit) (.yield PUnit.unit) 33 :=
        sync_bind (m := 33) (n := 0) rfl (sync_draw env .privateDrbg 32) (sync_pure _)
      conv =>
        arg 2
        rw [Std.Legacy.Range.forIn'.loop.eq_def, dite_eq_left more]
      exact sync_bind (m := 33) (n := 33*n) (by omega) step (ih (i+1) (by omega))
  exact loop 3 0 rfl

private theorem sync_anchors (env : Env) (ders : List Bytes)
    (plain : ∀ der ∈ ders, PlainAnchor der) :
    Sync (forIn ders PUnit.unit fun der _ => do
        anchorDecodes (drawForSetup env .privateDrbg) (fun {_} _ => Spec.loops) der
        pure (ForInStep.yield PUnit.unit))
      (forIn ders PUnit.unit fun der _ => do
        anchorDecodes (draw env .privateDrbg) (fun {_} _ => Spec.loops) der
        pure (ForInStep.yield PUnit.unit)) PUnit.unit 0 := by
  induction ders with
  | nil => rw [List.forIn_nil, List.forIn_nil]; exact sync_pure _
  | cons d ds ih =>
    rw [List.forIn_cons, List.forIn_cons]
    refine sync_bind (a := ForInStep.yield PUnit.unit) (m := 0) (n := 0) rfl ?_ ?_
    rotate_left
    · exact ih (fun x hx => plain _ (List.mem_cons_of_mem _ hx))
    refine sync_bind (a := ()) (m := 0) (n := 0) rfl ?_ (sync_pure _)
    obtain ⟨base, key⟩ := plain d List.mem_cons_self
    unfold anchorDecodes
    dsimp only
    rw [base, key]
    exact sync_pure _

public theorem setup_meter (env : Env) (cfg : Config) (ans : Answers)
    (plain : ∀ der ∈ cfg.anchors, PlainAnchor der) :
    ∃ rng, (Rng.setup env cfg).run.run ans = .done rng ∧
      (setupDraws env cfg).run.run ans = .done (rng, 116) := by
  let p : Action Unit := do
    discard (drawForSetup env .publicDrbg 16)
    for _ in [:3] do discard (drawForSetup env .privateDrbg 32)
    for der in cfg.anchors do
      anchorDecodes (drawForSetup env .privateDrbg) (fun {_} _ => Spec.loops) der
  let q : LoggedAction Unit := do
    discard (draw env .publicDrbg 16)
    for _ in [:3] do discard (draw env .privateDrbg 32)
    for der in cfg.anchors do
      anchorDecodes (draw env .privateDrbg) (fun {_} _ => Spec.loops) der
  have sync : Sync p q () 116 := by
    unfold p q
    refine sync_bind (n := 99) rfl (sync_draw env .publicDrbg 16) ?_
    refine sync_bind (n := 0) rfl (sync_three env) ?_
    exact sync_bind (n := 0) rfl (sync_anchors env cfg.anchors plain) (sync_pure ())
  obtain ⟨rng, c, hp, hq⟩ := sync Rng.empty 0 ans (fun _ => 0)
  refine ⟨rng, ?_, ?_⟩
  · unfold Rng.setup HostComp.run
    change ((p.run Rng.empty >>= fun x => pure x.2).run.runFrom ans (fun _ => 0)).1 = _
    rw [bind_done _ hp]
    rfl
  · unfold setupDraws HostComp.run
    change ((q.run (Rng.empty, 0) >>= fun x => pure x.2).run.runFrom ans (fun _ => 0)).1 = _
    rw [bind_done _ hq]
    rfl

open Site in
public theorem selected_plain {a b : Site.Candidate} (distinct : ∀ s, a.ca s ≠ b.ca s)
    (ha : a.Binds) (hb : b.Binds) (seed : Bytes) :
    ∀ der ∈ (profile (selectIssuer a b) seed).cfg.anchors, PlainAnchor der := by
  intro der mem
  obtain ⟨root, dec, pub⟩ := select_binding distinct ha hb (half seed 0) (key seed)
  change Spec.X509.decode (chain (selectIssuer a b) seed).root = some root at dec
  change der ∈ (config (chain (selectIssuer a b) seed).root).anchors at mem
  simp only [config, dec, Option.isSome_some, ite_true, List.mem_singleton] at mem
  rw [mem]
  exact ed_plain _ root _ dec pub


/-- The grid answers every clock query with the same nanosecond count.
Changing only the clock counter cannot affect the returned value of any
host computation, even one that interleaves time and randomness. -/
private theorem clock_shift {α : Type} (p : HostComp α) (epoch : Nat) (bs : Bytes)
    (c d : HostOp → Nat) (same : c .randomByte = d .randomByte) :
    (p.runFrom (gridHost epoch bs 0) c).1 = (p.runFrom (gridHost epoch bs 0) d).1 := by
  induction p generalizing c d with
  | pure a => rfl
  | call op next ih =>
    rw [HostComp.runFrom, HostComp.runFrom]
    have eq : gridHost epoch bs 0 op (c op) = gridHost epoch bs 0 op (d op) := by
      cases op with
      | randomByte => rw [same]
      | clock => rfl
    rw [eq]
    apply ih
    cases op <;> simp [same]

attribute [local irreducible] Rng.setup setupDraws

private theorem bind_return {α β : Type} (x : PartialComp α) (f : α → β)
    (ans : Answers) (a : α) (h : x.run.run ans = .done a) :
    (x >>= fun y => pure (f y)).run.run ans = .done (f a) := by
  unfold HostComp.run at h ⊢
  generalize he : x.run.runFrom ans (fun _ => 0) = run at h
  obtain ⟨value, counts⟩ := run
  change value = .done a at h
  subst value
  rw [bind_done _ he]
  rfl

private theorem grid_now_bind {α : Type} (f : Nat → PartialComp α) (epoch : Nat) (bs : Bytes) :
    ((liftM HostComp.now : PartialComp Nat) >>= f).run.run (gridHost epoch bs 0) =
      (f epoch).run.run (gridHost epoch bs 0) := by
  let c : HostOp → Nat := fun op => if op = .clock then 1 else 0
  have time : HostComp.now.runFrom (gridHost epoch bs 0) (fun _ => 0) = (epoch, c) := by
    change (gridHost epoch bs 0 .clock 0 / 10^9, c) = (epoch, c)
    rw [grid_clock epoch bs 0 0]
  unfold HostComp.run
  rw [bind_done _ (lift_done time)]
  exact clock_shift (f epoch).run epoch bs c (fun _ => 0) rfl

/-- Erase the replay all the way to the actual TLS setup call. Its
initial clock query advances only the clock counter on this fixed host. -/
public theorem grid_setup_meter (addr : Vector UInt8 4) (cfg : Config)
    (epoch : Nat) (bs : Bytes) (plain : ∀ der ∈ cfg.anchors, PlainAnchor der) :
    ∃ st, (Spec.TlsConn.setup addr cfg).run.run (gridHost epoch bs 0) = .done st ∧
      (setupDraws ⟨addr, epoch⟩ cfg).run.run (gridHost epoch bs 0) = .done (st.rng, 116) := by
  obtain ⟨rng, init, charge⟩ := setup_meter ⟨addr, epoch⟩ cfg (gridHost epoch bs 0) plain
  refine ⟨{ cfg, rng }, ?_, charge⟩
  unfold Spec.TlsConn.setup
  rw [grid_now_bind]
  exact bind_return (Rng.setup ⟨addr, epoch⟩ cfg) (fun r => ({ cfg, rng := r } : State))
    (gridHost epoch bs 0) rng init
end TlsAuthentication.Witness.HostUse
