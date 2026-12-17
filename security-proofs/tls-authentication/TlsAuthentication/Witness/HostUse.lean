module

public import TlsAuthentication.Witness.Selection
public import TlsAuthentication.Foundations.Population
import all Spec
import all tls.Connection
import all tls.Connection.State
import all tls.Random
import all Drbg
import all Init.Data.Range.Basic
import all PublicKey
import all HostComp
import all Partial

/-!
# Metering the reference client on adaptive schedules

Only setup and connect can request random bytes in the authentication
experiment. The other allowed calls still advance the host part number,
and their actual returned result and state still determine the continuation.
-/
namespace TlsAuthentication.Witness.HostUse
open Targets Foundations Composition Experiment Spec.TlsConn

/-- Neither moving bytes through the BIOs nor inspecting the last error
requests any host random bytes. The clock query has a separate counter. -/
public theorem no_draw (addr : Vector UInt8 4) (st : State) (ans : Spec.Answers)
    (cmd : Command) (h : cmd ≠ .connect) :
    ((step addr st cmd.call).run.runFrom ans (fun _ => 0)).2 .randomByte = 0 := by
  cases cmd with
  | connect => exact (h rfl).elim
  | feed bs => rfl
  | getError ret => rfl
  | drain n =>
    rcases st with ⟨cfg, rng, stage, ⟨input, exhausted, output⟩, records, received, alerts, status, events⟩
    cases n <;> cases output <;> rfl

attribute [local irreducible] step setup

/-- Retain only the random-byte test on connect. A loop is metered and
ends the branch just as in `Targets.stepBudget`. -/
@[expose] public def connects (i : Implementation) (host : Spec.Host) (l : Limits) :
    Plan Call Result World → Nat → i.State → Prop
  | .stop _, _, _ => True
  | .ask q next, k, st =>
    let (result, counts) := (i.step st q).run.runFrom (host (k + 1)) (fun _ => 0)
    (q = .connect → counts .randomByte ≤ l.bytesPerPart) ∧
    match result with
    | .loops => True
    | .done (st', r) => connects i host l (next r) (k + 1) st'

private theorem step_iff {S : Type} (addr : Vector UInt8 4) (host : Spec.Host)
    (l : Limits) (srv : Server S) (script : Script) (s : S) (pending : History)
    (past : List ServerSend) (n k : Nat) (st : (spec addr).State)
    (within : Within n script) (enough : k + n ≤ l.rounds) :
    stepBudget (spec addr) host l ((compile srv script s pending).plan past) k st ↔
      connects (spec addr) host l ((compile srv script s pending).plan past) k st := by
  induction script generalizing s pending past n k st with
  | stop => rw [compile, Schedule.plan, stepBudget, connects]
  | server id packet next ih =>
    cases n with
    | zero => contradiction
    | succ n =>
      rw [Within] at within
      rw [compile]
      exact ih _ _ _ _ _ _ _ (within _) (by omega)
  | corrupt key next ih =>
    cases n with
    | zero => contradiction
    | succ n =>
      rw [Within] at within
      rw [compile]
      exact ih _ _ _ _ _ _ _ (within _) (by omega)
  | client cmd next ih =>
    cases n with
    | zero => contradiction
    | succ n =>
      rw [Within] at within
      rw [compile, Schedule.plan, stepBudget, connects]
      generalize e : ((spec addr).step st cmd.call).run.runFrom (host (k+1)) (fun _ => 0) = run
      obtain ⟨result, counts⟩ := run
      dsimp only
      have cost : (counts .randomByte ≤ l.bytesPerPart) ↔
          (cmd.call = .connect → counts .randomByte ≤ l.bytesPerPart) := by
        refine ⟨fun le _ => le, fun h => ?_⟩
        by_cases t : cmd = .connect
        · exact h (by rw [t]; rfl)
        · have zero := no_draw addr st (host (k+1)) cmd t
          change (((spec addr).step st cmd.call).run.runFrom (host (k+1)) (fun _ => 0)).2
            .randomByte = 0 at zero
          rw [e] at zero
          exact Nat.le_trans (Nat.le_of_eq zero) (Nat.zero_le _)
      rw [and_iff_right (show k < l.rounds by omega), ← cost]
      apply and_congr_right
      intro _
      cases result with
      | loops => exact Iff.rfl
      | done sr =>
        obtain ⟨st', r⟩ := sr
        dsimp only
        split
        · rw [stepBudget, connects]
        · exact ih r _ _ _ _ _ _ (within r) (by omega)

/-- The two residual tests use exactly the reference setup and its returned state. -/
@[expose] public def setupAndConnect (i : Implementation) (x : Input) (l : Limits) : Prop :=
  let (result, counts) := (i.setup x.config).run.runFrom (x.host 0) (fun _ => 0)
  counts .randomByte ≤ l.bytesPerPart ∧
  match result with
  | .loops => True
  | .done st => connects i x.host l x.plan 0 st

public theorem host_use_iff {Ω S : Type} (d : Deployment Ω S) :
    d.game.HostUse ↔ ∀ a ω, d.law.support ω →
      setupAndConnect (spec d.address) (d.game.sample a ω).input d.limits := by
  have each : ∀ a ω, d.law.support ω →
      (usesBudget (spec d.address) (d.game.sample a ω).input d.limits ↔
        setupAndConnect (spec d.address) (d.game.sample a ω).input d.limits) := by
    intro a ω hw
    unfold usesBudget setupAndConnect
    generalize ((spec d.address).setup (d.game.sample a ω).input.config).run.runFrom
      ((d.game.sample a ω).input.host 0) (fun _ => 0) = run
    obtain ⟨result, counts⟩ := run
    dsimp only
    apply and_congr_right
    intro _
    cases result with
    | loops => exact Iff.rfl
    | done st =>
      exact step_iff d.address (d.host ω) d.limits d.server (d.game.script a ω)
        (d.initial ω) [] [] d.limits.rounds 0 st (bounded d a ω hw) (by rw [Nat.zero_add]; exact Nat.le_refl _)
  exact ⟨fun h a ω hw => (each a ω hw).mp (h a ω hw),
    fun h a ω hw => (each a ω hw).mpr (h a ω hw)⟩


section Setup
open Spec (HostComp HostOp PartialComp)

private theorem run_bind {α β : Type} (x : HostComp α) (f : α → HostComp β)
    (ans : Spec.Answers) (c : HostOp → Nat) :
    (x.bind f).runFrom ans c =
    (f (x.runFrom ans c).1).runFrom ans (x.runFrom ans c).2 := by
  induction x generalizing c with
  | pure a => rfl
  | call op next ih =>
    rw [HostComp.bind, HostComp.runFrom, HostComp.runFrom]
    exact ih _ _

private def Meter {α : Type} (x : HostComp α) (n : Nat) (Q : α → Prop) : Prop :=
  ∀ ans c, (x.runFrom ans c).2 .randomByte ≤ c .randomByte + n ∧ Q (x.runFrom ans c).1

private theorem meter_bind {α β : Type} {x : HostComp α} {f : α → HostComp β}
    {n m k : Nat} {P : α → Prop} {Q : β → Prop}
    (le : n + m ≤ k) (h : Meter x n P) (t : ∀ a, P a → Meter (f a) m Q) :
    Meter (x.bind f) k Q := by
  intro ans c
  rw [run_bind]
  obtain ⟨le₁, p⟩ := h ans c
  obtain ⟨le₂, q⟩ := t _ p ans (x.runFrom ans c).2
  exact ⟨by omega, q⟩

private theorem meter_rand (n : Nat) :
    Meter (HostComp.randomBytes n) n (fun _ => True) := by
  induction n with
  | zero => exact fun _ _ => ⟨Nat.le_refl _, trivial⟩
  | succ n ih =>
    rw [HostComp.randomBytes]
    refine meter_bind (n := 1) (m := n) (P := fun _ => True) (by omega) ?_ ?_
    · exact fun _ _ => ⟨Nat.le_refl _, trivial⟩
    intro b _
    refine meter_bind (m := 0) (by omega) ih ?_
    exact fun _ _ _ _ => ⟨Nat.le_refl _, trivial⟩

private def Opt {α : Type} (x : OptionT HostComp α) (n : Nat) (P : α → Prop) : Prop :=
  Meter x.run n (fun p => ∀ a, p = some a → P a)

private theorem opt_bind {α β : Type} {x : OptionT HostComp α} {f : α → OptionT HostComp β}
    {n m k : Nat} {P : α → Prop} {Q : β → Prop}
    (le : n + m ≤ k) (h : Opt x n P) (t : ∀ a, P a → Opt (f a) m Q) :
    Opt (x >>= f) k Q := by
  let next : Option α → HostComp (Option β) := fun
    | some v => (f v).run
    | none => pure none
  change Meter (x.run.bind next) k (fun p => ∀ b, p = some b → Q b)
  refine meter_bind le h ?_
  rintro (_ | a) ha
  · exact fun _ c => ⟨Nat.le_add_right _ _, fun _ he => nomatch he⟩
  · exact t a (ha _ rfl)

private theorem opt_pure {α : Type} {a : α} {k : Nat} {P : α → Prop} (h : P a) :
    Opt (pure a) k P := by
  intro ans c
  exact ⟨Nat.le_add_right _ _, fun x hx => (Option.some.inj hx : a = x) ▸ h⟩

private theorem opt_fail {α : Type} {k : Nat} {P : α → Prop} :
    Opt failure k P :=
  fun _ _ => ⟨Nat.le_add_right _ _, fun _ he => nomatch he⟩

private def Clean (now k : Nat) (rng : Rng) : Prop :=
  ∀ d, rng.primary = some d → d.time = now ∧ d.drbg.reseedCounter ≤ k

private theorem moved {now k : Nat} {rng : Rng} (h : Clean now k rng)
    (priv : Bool) (d : Drbg) : Clean now k (rng.setSecondary priv d) := by
  cases priv <;> exact h

private theorem generate_counter {σ : Type} {m : Spec.Drbg.Mechanism σ} {d d' : Spec.Drbg.Drbg σ}
    {n : Nat} {adin out : Bytes}
    (h : Spec.Drbg.generate m d n adin = some (out, d')) :
    d'.reseedCounter = d.reseedCounter + 1 := by
  unfold Spec.Drbg.generate at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  split at h <;> try contradiction
  obtain ⟨⟨_,_⟩, _, eq⟩ := Option.map_eq_some_iff.mp h
  cases eq
  rfl

private theorem initial_counter {σ : Type} {m : Spec.Drbg.Mechanism σ} {d : Spec.Drbg.Drbg σ}
    {e nonce : Bytes} {pers : Option Bytes}
    (h : Spec.Drbg.instantiate m e nonce pers = some d) : d.reseedCounter = 1 := by
  unfold Spec.Drbg.instantiate at h
  dsimp only at h
  split at h <;> try contradiction
  split at h <;> try contradiction
  obtain ⟨_, _, rfl⟩ := Option.map_eq_some_iff.mp h
  rfl



private theorem clean_mono {now k j : Nat} {rng : Rng}
    (h : Clean now k rng) (le : k ≤ j) : Clean now j rng :=
  fun d e => ⟨(h d e).1, Nat.le_trans (h d e).2 le⟩

private theorem clean_primary {now k : Nat} {rng : Rng} (h : Clean now k rng)
    (lt : k < 256) (addr : Vector UInt8 4) (n : Nat) (adin : Bytes) :
    Opt (primaryRequest addr now rng n adin) 0 (fun v => Clean now (k+1) v.2) := by
  unfold primaryRequest
  cases hp : rng.primary with
  | none => exact opt_fail
  | some d =>
    obtain ⟨time, ctr⟩ := h _ hp
    have notDue : due d primaryInterval primaryTimeInterval now = false := by
      have small : d.drbg.reseedCounter < primaryInterval := Nat.lt_of_le_of_lt ctr lt
      simp [due, time, Nat.not_le.mpr small, primaryTimeInterval]
    simp only [notDue, Bool.false_eq_true, ite_false]
    refine opt_bind (n := 0) (m := 0) (P := fun x => x = (d, adin)) (Nat.le_refl _)
      (opt_pure rfl) ?_
    rintro _ rfl
    dsimp only
    cases gen : Spec.Drbg.generate mechanism d.drbg n adin with
    | none => exact opt_fail
    | some p =>
      obtain ⟨out, d'⟩ := p
      apply opt_pure
      intro j eq
      cases eq
      exact ⟨time, (generate_counter gen) ▸ Nat.succ_le_succ ctr⟩

private theorem start_primary {now k : Nat} {rng : Rng} (h : Clean now k rng)
    (pos : 1 ≤ k) (addr : Vector UInt8 4) :
    Opt (instantiatePrimary addr now rng) 48 (Clean now k) := by
  unfold instantiatePrimary
  cases rng.primary with
  | some _ => exact opt_pure h
  | none =>
    refine opt_bind (n := 48) (m := 0) (P := fun _ => True) (Nat.le_refl _) ?_ ?_
    · unfold seedSource
      unfold Opt
      refine meter_bind (n := 48) (m := 0) (P := fun _ => True) (Nat.le_refl _) ?_ ?_
      · refine meter_bind (m := 0) (Nat.le_refl _) (meter_rand 48) ?_
        exact fun _ _ _ _ => ⟨Nat.le_refl _, trivial⟩
      · exact fun _ _ _ _ => ⟨Nat.le_refl _, fun _ _ => trivial⟩
    intro e _
    cases inst : Spec.Drbg.instantiate mechanism e [] (some personalization) with
    | none => exact opt_fail
    | some d =>
      apply opt_pure
      intro j eq
      cases eq
      exact ⟨rfl, Nat.le_trans (Nat.le_of_eq (initial_counter inst)) pos⟩



private theorem start_secondary {now k : Nat} {rng : Rng} (h : Clean now k rng)
    (pos : 1 ≤ k) (lt : k < 256) (addr : Vector UInt8 4) (priv : Bool) :
    Opt (instantiateSecondary addr now rng priv) 48 (Clean now (k+1)) := by
  unfold instantiateSecondary
  cases rng.secondary priv with
  | some _ => exact opt_pure (clean_mono h (Nat.le_succ _))
  | none =>
    refine opt_bind (m := 0) (Nat.le_refl _) (start_primary h pos addr) ?_
    intro x hx
    refine opt_bind (m := 0) (Nat.le_refl _) (clean_primary hx lt addr 48 addr.toList) ?_
    rintro ⟨e, y⟩ hy
    dsimp only
    cases Spec.Drbg.instantiate mechanism e [] (some personalization) with
    | none => exact opt_fail
    | some d => exact opt_pure (moved hy _ _)

private theorem clean_secondary {now k : Nat} {rng : Rng} (h : Clean now k rng)
    (lt : k < 256) (addr : Vector UInt8 4) (priv : Bool) (n : Nat) :
    Opt (secondaryRequest addr now rng priv n) 0 (fun v => Clean now (k+1) v.2) := by
  have finish (d : Drbg) (x : Rng) (hx : Clean now (k+1) x) :
      Opt (match Spec.Drbg.generate mechanism d.drbg n [] with
        | some (out, drbg) => pure (out, x.setSecondary priv {d with drbg})
        | _ => failure) 0 (fun v : Bytes × Rng => Clean now (k+1) v.2) := by
    cases Spec.Drbg.generate mechanism d.drbg n [] with
    | none => exact opt_fail
    | some p =>
      obtain ⟨out, d'⟩ := p
      exact opt_pure (moved hx _ _)
  unfold secondaryRequest
  cases rng.secondary priv with
  | none => exact opt_fail
  | some d =>
    cases rng.primary with
    | none => exact opt_fail
    | some p =>
      dsimp only
      split
      · refine opt_bind (m := 0) (Nat.le_refl _) (clean_primary h lt addr 32 addr.toList) ?_
        rintro ⟨e, x⟩ hx
        dsimp only
        cases Spec.Drbg.reseed mechanism d.drbg e [] with
        | none => exact opt_fail
        | some d' =>
          cases x.primary with
          | none => exact opt_fail
          | some pr =>
            refine opt_bind (n := 0) (m := 0) (P := fun v => Clean now (k+1) v.2)
              (Nat.le_refl _) (opt_pure hx) ?_
            rintro ⟨d'', y⟩ hy
            exact finish d'' y hy
      · refine opt_bind (n := 0) (m := 0) (P := fun v => Clean now (k+1) v.2)
          (Nat.le_refl _) (opt_pure (clean_mono h (Nat.le_succ _))) ?_
        rintro ⟨d', x⟩ hx
        exact finish d' x hx

private theorem draw_small {env : Env} {k : Nat} {rng : Rng} (h : Clean env.now k rng)
    (pos : 1 ≤ k) (lt : k+1 < 256) (source : RandomSource) (n : Nat)
    (count : 0 < n ∧ n < 2^16) :
    Opt (rng.draw env source n) 48 (fun v => Clean env.now (k+2) v.2) := by
  unfold Rng.draw Spec.TlsConn.bytes
  refine opt_bind (m := 0) (Nat.le_refl _) (start_secondary h pos (by omega) _ _) ?_
  intro x hx
  simp only [Nat.div_eq_of_lt count.2, Nat.mod_eq_of_lt count.2, Nat.ne_of_gt count.1,
    ite_false, List.replicate_zero, List.nil_append, List.foldlM_cons, List.foldlM_nil]
  refine opt_bind (n := 0) (m := 0) (P := fun v => Clean env.now (k+2) v.2)
    (Nat.le_refl _) ?_ (fun v hv => opt_pure hv)
  refine opt_bind (m := 0) (Nat.le_refl _) (clean_secondary hx lt _ _ _) ?_
  rintro ⟨_, y⟩ hy
  exact opt_pure hy



private abbrev Action := StateT Rng PartialComp

private def PM {α : Type} (x : PartialComp α) (cost : Nat) (P : α → Prop) :=
  Meter x.run cost (fun y => ∀ a, y = .done a → P a)

private theorem pm_bind {α β : Type} {x : PartialComp α} {f : α → PartialComp β}
    {n m k : Nat} {P : α → Prop} {Q : β → Prop}
    (le : n + m ≤ k) (h : PM x n P) (t : ∀ a, P a → PM (f a) m Q) :
    PM (x >>= f) k Q := by
  let next : Spec.Partial α → HostComp (Spec.Partial β) := fun
    | .done v => (f v).run
    | .loops => pure .loops
  change Meter (x.run.bind next) k (fun y => ∀ b, y = .done b → Q b)
  refine meter_bind le h ?_
  rintro (a | _) ha
  · exact t a (ha _ rfl)
  · exact fun _ _ => ⟨Nat.le_add_right _ _, fun _ he => nomatch he⟩

private theorem pm_pure {α : Type} {a : α} {k : Nat} {P : α → Prop} (h : P a) :
    PM (pure a) k P := by
  intro ans c
  exact ⟨Nat.le_add_right _ _, fun x hx => (Spec.Partial.done.inj hx : a = x) ▸ h⟩

private theorem pm_lift {α : Type} {x : HostComp α} {n : Nat} {P : α → Prop} (h : Meter x n P) :
    PM (liftM x) n P := by
  change Meter (x.bind fun a => .pure (Spec.Partial.done a)) n (fun y => ∀ b, y = .done b → P b)
  refine meter_bind (m := 0) (Nat.le_refl _) h ?_
  exact fun a ha => pm_pure ha

private def SM {α : Type} (x : Action α) (env : Env) (k j cost : Nat) :=
  ∀ rng, Clean env.now k rng → PM (x.run rng) cost (fun v => Clean env.now j v.2)

private theorem sm_bind {α β : Type} {x : Action α} {f : α → Action β}
    {n m b k i j : Nat} {env : Env}
    (le : n + m ≤ b) (h : SM x env k i n) (t : ∀ a, SM (f a) env i j m) :
    SM (x >>= f) env k j b := by
  intro rng hr
  change PM (x.run rng >>= fun (a, r) => (f a).run r) b _
  refine pm_bind le (h rng hr) ?_
  rintro ⟨a, r⟩ ha
  exact t a r ha

private theorem sm_pure {α : Type} {x : α} {k j b : Nat} {env : Env} (le : k ≤ j) :
    SM (pure x) env k j b :=
  fun _ h => pm_pure (clean_mono h le)

private theorem sm_draw (env : Env) (src : RandomSource) (n k : Nat)
    (pos : 1 ≤ k) (lt : k+1 < 256) (count : 0 < n ∧ n < 2^16) :
    SM (discard (drawForSetup env src n)) env k (k+2) 48 := by
  change SM (drawForSetup env src n >>= fun _ => pure PUnit.unit) env k (k+2) 48
  refine sm_bind (n := 48) (m := 0) (i := k+2) (Nat.le_refl _) ?_ (fun _ => sm_pure (Nat.le_refl _))
  intro rng h
  unfold drawForSetup
  change PM (do
    match ← (rng.draw env src n).run with
    | some (out, next) => return (some out, next)
    | none => return (none, rng)) 48 _
  have draw := draw_small (env := env) h pos lt src n count
  refine pm_bind (m := 0) (Nat.le_refl _) (pm_lift draw) ?_
  rintro (_ | ⟨bs, r⟩) hs
  · exact pm_pure (clean_mono h (by omega))
  · exact pm_pure (hs _ rfl)



private theorem three_draws (env : Env) :
    SM (forIn [:3] PUnit.unit (fun _ _ => do
      discard (drawForSetup env .privateDrbg 32)
      pure (ForInStep.yield PUnit.unit))) env 3 9 144 := by
  let f := fun (_ : Nat) (_ : PUnit) => do
    discard (drawForSetup env .privateDrbg 32)
    pure (ForInStep.yield PUnit.unit)
  have loop (fuel i : Nat) (left : fuel+i = 3) (a : PUnit) :
      SM (Std.Legacy.Range.forIn'.loop [:3] (fun i _ => f i) a i
        (by change (i-0)%1 = 0; omega) (Nat.zero_le _)) env (3+2*i) 9 (48*fuel) := by
    induction fuel generalizing i a with
    | zero =>
      have endRange : ¬i < ([:3] : Std.Legacy.Range).stop := by change ¬i < 3; omega
      rw [Std.Legacy.Range.forIn'.loop.eq_def, dite_eq_right endRange]
      exact sm_pure (by omega)
    | succ n ih =>
      have more : i < ([:3] : Std.Legacy.Range).stop := by change i < 3; omega
      rw [Std.Legacy.Range.forIn'.loop.eq_def, dite_eq_left more]
      refine sm_bind (n := 48) (m := 48*n) (i := 3+2*(i+1)) (by omega) ?_ ?_
      · unfold f
        refine sm_bind (m := 0) (Nat.le_refl _)
          (sm_draw env .privateDrbg 32 _ (by omega) (by omega) (by decide)) ?_
        exact fun _ => sm_pure (by omega)
      rintro (stop | next)
      · exact sm_pure (by omega)
      · exact ih (i+1) (by omega) next
  exact loop 3 0 rfl PUnit.unit

/-- Neither binary-curve decoder is used by this anchor. -/
@[expose] public def PlainAnchor (der : Bytes) : Prop :=
  let spki := (Spec.X509.decode der).map (·.tbsCertificate.subjectPublicKeyInfo)
  spki.bind Spec.Keys.binaryBase? = none ∧ spki.bind Spec.Keys.binaryKey? = none

private theorem check_anchors (env : Env) (ders : List Bytes)
    (plain : ∀ der ∈ ders, PlainAnchor der) (a : PUnit) :
    SM (forIn ders a (fun der _ => do
      anchorDecodes (drawForSetup env .privateDrbg) (fun {_} _ => Spec.loops) der
      pure (ForInStep.yield PUnit.unit))) env 9 9 0 := by
  induction ders generalizing a with
  | nil => rw [List.forIn_nil]; exact sm_pure (Nat.le_refl _)
  | cons d ds ih =>
    rw [List.forIn_cons]
    refine sm_bind (n := 0) (m := 0) (i := 9) (Nat.le_refl _) ?_ ?_
    · refine sm_bind (n := 0) (m := 0) (i := 9) (Nat.le_refl _) ?_
        (fun _ => sm_pure (Nat.le_refl _))
      obtain ⟨base, key⟩ := plain d List.mem_cons_self
      unfold anchorDecodes
      dsimp only
      rw [base, key]
      exact sm_pure (Nat.le_refl _)
    · rintro (stop | next)
      · exact sm_pure (Nat.le_refl _)
      · exact ih (fun x hx => plain _ (List.mem_cons_of_mem _ hx)) next



private theorem rng_setup (env : Env) (cfg : Config)
    (plain : ∀ der ∈ cfg.anchors, PlainAnchor der) :
    PM (Rng.setup env cfg) 192 (fun _ => True) := by
  let draws : Action Unit := do
    discard (drawForSetup env .publicDrbg 16)
    for _ in [:3] do discard (drawForSetup env .privateDrbg 32)
    for der in cfg.anchors do
      anchorDecodes (drawForSetup env .privateDrbg) (fun {_} _ => Spec.loops) der
  have metered : SM draws env 1 9 192 := by
    unfold draws
    refine sm_bind (m := 144) (Nat.le_refl _) (sm_draw env .publicDrbg 16 1
      (Nat.le_refl _) (by decide) (by decide)) ?_
    intro _
    refine sm_bind (m := 0) (Nat.le_refl _) (three_draws env) ?_
    intro _
    refine sm_bind (m := 0) (Nat.le_refl _) (check_anchors env cfg.anchors plain _) ?_
    exact fun _ => sm_pure (Nat.le_refl _)
  have empty : Clean env.now 1 Rng.empty := fun d hd => nomatch hd
  unfold Rng.setup
  refine pm_bind (m := 0) (Nat.le_refl _) (metered Rng.empty empty) ?_
  exact fun _ _ => pm_pure trivial

/-- Each of the four setup draws can initialize a primary from 48 host
bytes. We permit failed draws and retries. Under the primary counter invariant
none of these four draws can also request fresh reseed bytes. -/
public theorem setup_bound (addr : Vector UInt8 4) (cfg : Config) (ans : Spec.Answers)
    (plain : ∀ der ∈ cfg.anchors, PlainAnchor der) :
    ((setup addr cfg).run.runFrom ans (fun _ => 0)).2 .randomByte ≤ 192 := by
  have m : PM (setup addr cfg) 192 (fun _ => True) := by
    unfold setup
    have clock : Meter HostComp.now 0 (fun _ => True) :=
      fun _ _ => ⟨Nat.le_refl _, trivial⟩
    refine pm_bind (m := 192) (Nat.le_refl _) (pm_lift clock) ?_
    intro now _
    refine pm_bind (m := 0) (Nat.le_refl _) (rng_setup ⟨addr, now⟩ cfg plain) ?_
    exact fun _ _ => pm_pure trivial
  exact (m ans (fun _ => 0)).1

open Spec.Keys

private theorem ec_not_ed (params : Option Spec.X509.OpenValue) (bs : Bytes)
    (k : Vector UInt8 32) :
    ecPublicKey params bs ≠ some (.ed25519 k) := by
  unfold ecPublicKey
  split
  · simp [Option.map_eq_some_iff]
  · split <;> simp [Option.map_eq_some_iff]

public theorem ed_plain (der : Bytes) (cert : Spec.X509.Certificate) (k : Vector UInt8 32)
    (dec : Spec.X509.decode der = some cert)
    (key : Authority.keyOf cert = some (.ed25519 k)) : PlainAnchor der := by
  let spki := cert.tbsCertificate.subjectPublicKeyInfo
  have diff : Spec.Algorithms.KeyAlgorithm.ofOid? spki.algorithm.algorithm ≠ some .ecPublicKey := by
    intro oid
    change Spec.Keys.publicKey spki = some (.ed25519 k) at key
    unfold Spec.Keys.publicKey at key
    split at key
    · contradiction
    · dsimp only at key
      rw [oid] at key
      exact ec_not_ed _ _ _ key
  unfold PlainAnchor
  rw [dec]
  change binaryBase? spki = none ∧ binaryKey? spki = none
  constructor
  · unfold binaryBase?
    split <;> first | rfl | contradiction
  · unfold binaryKey?
    rw [ite_eq_right diff]

end Setup


/-- Only the reference connect calls reached on this adaptive execution are
charged. We run setup to obtain the real starting state and terminate on
a setup loop, without imposing any setup budget in this predicate. -/
@[expose] public def connectCalls {Ω S : Type} (d : Deployment Ω S) : Prop :=
  ∀ a ω, d.law.support ω →
    let x := (d.game.sample a ω).input
    let (result, _) := ((spec d.address).setup x.config).run.runFrom (x.host 0) (fun _ => 0)
    match result with
    | .loops => True
    | .done st => connects (spec d.address) x.host d.limits x.plan 0 st

public theorem connect_iff {Ω S : Type} (d : Deployment Ω S)
    (wide : 192 ≤ d.limits.bytesPerPart)
    (plain : ∀ ω, d.law.support ω → ∀ der ∈ (d.publicInput ω).cfg.anchors, PlainAnchor der) :
    d.game.HostUse ↔ connectCalls d := by
  rw [host_use_iff]
  unfold connectCalls
  apply forall_congr'
  intro a
  apply forall_congr'
  intro ω
  apply forall_congr'
  intro hw
  let x := (d.game.sample a ω).input
  have cost : (((spec d.address).setup x.config).run.runFrom (x.host 0) (fun _ => 0)).2
      .randomByte ≤ d.limits.bytesPerPart :=
    Nat.le_trans (setup_bound d.address x.config (x.host 0) (plain ω hw)) wide
  unfold setupAndConnect
  dsimp only [x] at cost ⊢
  generalize ((spec d.address).setup (d.game.sample a ω).input.config).run.runFrom
      ((d.game.sample a ω).input.host 0) (fun _ => 0) = run at cost ⊢
  obtain ⟨result, counts⟩ := run
  dsimp only
  cases result <;> exact and_iff_right cost

open Site in
/-- The concrete selection scheme decodes an Ed25519 root. No premise
about the entropy of an anchor or behavior on attacker packets is needed
to remove the setup part of this obligation. -/
public theorem selected_host_iff {a b : Site.Candidate} (distinct : ∀ s, a.ca s ≠ b.ca s)
    (ha : a.Binds) (hb : b.Binds) (r : Site.Responder) :
    (deployment (selectIssuer a b) r).game.HostUse ↔
      connectCalls (deployment (selectIssuer a b) r) := by
  apply connect_iff _ (by exact (by decide : 192 ≤ 256))
  intro ω _ der mem
  let seed := ω.1.1
  obtain ⟨root, dec, pub⟩ := select_binding distinct ha hb (half seed 0) (key seed)
  change Spec.X509.decode (chain (selectIssuer a b) seed).root = some root at dec
  change der ∈ (config (chain (selectIssuer a b) seed).root).anchors at mem
  simp only [config, dec, Option.isSome_some, ite_true, List.mem_singleton] at mem
  rw [mem]
  exact ed_plain _ root _ dec pub

end TlsAuthentication.Witness.HostUse
