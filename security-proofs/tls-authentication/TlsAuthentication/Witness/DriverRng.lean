module

public import TlsAuthentication.Witness.DriverRngDraws
public import TlsAuthentication.Witness.DriverRngTicket
public import TlsAuthentication.Witness.DriverRngCookies
import all TlsAuthentication.Witness.SetupMeter
import all TlsAuthentication.Witness.HostUse
import all Spec
import all tls.Connection
import all tls.Connection.State
import all tls.Random
import all Init.Data.Range.Basic
import all HostComp
import all Partial

/-! # Replaying the four setup requests and the no-draw Ed25519 anchor loading -/

namespace TlsAuthentication.Witness.Site.SampleRun
open Targets Foundations Handshake Spec.TlsConn
open Spec (HostComp HostOp PartialComp Answers)

attribute [local irreducible] law key credential secret Rng.draw Rng.setup
  Spec.TlsConn.setup gridHost profile ca

private abbrev Count := HostOp → Nat
private abbrev Act := StateT Rng PartialComp

private def Executes {α : Type} (ans : Answers) (p : Act α)
    (r : Rng) (i : Count) (v : α) (s : Rng) (j : Count) : Prop :=
  (p.run r).run.runFrom ans i = (.done (v,s),j)

variable {ans : Answers} {r s u : Rng} {i j k : Count}
  {env : Env} {src : RandomSource} {n : Nat}

private theorem ret {α : Type} (a : α) : Executes ans (pure a) r i a r i := rfl

private theorem seq {α β : Type} {p : Act α} {f : α → Act β} {a : α} {b : β}
    (h : Executes ans p r i a s j) (t : Executes ans (f a) s j b u k) :
    Executes ans (p >>= f) r i b u k := by
  unfold Executes at h t ⊢
  exact (HostUse.bind_done (fun (v, st) => (f v).run st) h).trans t

private theorem setup_request {bs : Bytes}
    (draw : (r.draw env src n).run.runFrom ans i = (some (bs,s),j)) :
    Executes ans (discard (drawForSetup env src n)) r i PUnit.unit s j := by
  let next : Option (Bytes × Rng) → PartialComp (Option Bytes × Rng) := fun
    | some (out, st) => pure (some out, st)
    | none => pure (none, r)
  have eq : Executes ans (drawForSetup env src n) r i (some bs) s j :=
    HostUse.bind_done next (HostUse.lift_done draw)
  exact seq (f := fun _ => pure PUnit.unit) eq (ret PUnit.unit)

private theorem fixed_request {bs : Bytes}
    (draw : (r.draw env src n).run = .pure (some (bs,s))) :
    Executes ans (discard (drawForSetup env src n)) r i PUnit.unit s i :=
  setup_request (bs := bs) (by rw [draw]; rfl)

private theorem three {m : Rng}
    (a : Executes ans (discard (drawForSetup env .privateDrbg 32)) r i PUnit.unit s i)
    (b : Executes ans (discard (drawForSetup env .privateDrbg 32)) s i PUnit.unit m i)
    (d : Executes ans (discard (drawForSetup env .privateDrbg 32)) m i PUnit.unit u i) :
    Executes ans (forIn [:3] PUnit.unit fun _ _ => do
      discard (drawForSetup env .privateDrbg 32)
      pure (ForInStep.yield PUnit.unit)) r i PUnit.unit u i := by
  let f := fun (_ : Nat) (_ : PUnit) => do
    discard (drawForSetup env .privateDrbg 32)
    pure (ForInStep.yield PUnit.unit)
  let loop := fun (z : Nat) => Std.Legacy.Range.forIn'.loop [:3]
    (fun t _ => f t) PUnit.unit z (by change (z-0)%1 = 0; omega) (Nat.zero_le _)
  have step (z : Nat) (hz : z < 3) (x y : Rng)
      (h : Executes ans (discard (drawForSetup env .privateDrbg 32)) x i PUnit.unit y i)
      (t : Executes ans (loop (z+1)) y i PUnit.unit u i) :
      Executes ans (loop z) x i PUnit.unit u i := by
    unfold loop
    rw [Std.Legacy.Range.forIn'.loop.eq_def, dite_eq_left hz]
    have ex : Executes ans (f z PUnit.unit) x i (.yield PUnit.unit) y i :=
      seq h (ret _)
    exact seq ex t
  refine step 0 (by decide) r s a (step 1 (by decide) s m b (step 2 (by decide) m u d ?_))
  unfold loop
  rw [Std.Legacy.Range.forIn'.loop.eq_def, dite_eq_right (by decide)]
  exact ret _

private theorem anchors (ds : List Bytes) (plain : ∀ d ∈ ds, HostUse.PlainAnchor d) :
    Executes ans (forIn ds PUnit.unit fun der _ => do
      anchorDecodes (drawForSetup env .privateDrbg) (fun {_} _ => Spec.loops) der
      pure (ForInStep.yield PUnit.unit)) r i PUnit.unit r i := by
  induction ds with
  | nil => rw [List.forIn_nil]; exact ret _
  | cons d ds ih =>
    rw [List.forIn_cons]
    obtain ⟨base,key⟩ := plain d List.mem_cons_self
    have h : Executes ans (anchorDecodes (drawForSetup env .privateDrbg)
        (fun {_} _ => Spec.loops) d) r i () r i := by
      unfold anchorDecodes
      dsimp only
      rw [base, key]
      exact ret _
    refine seq (a := ForInStep.yield PUnit.unit) (seq h (ret _)) ?_
    exact ih (fun x hx => plain x (List.mem_cons_of_mem _ hx))

private theorem setup_seq {cfg : Config} {m l : Rng}
    (plain : ∀ d ∈ cfg.anchors, HostUse.PlainAnchor d)
    (first : Executes ans (discard (drawForSetup env .publicDrbg 16)) Rng.empty i PUnit.unit r j)
    (b : Executes ans (discard (drawForSetup env .privateDrbg 32)) r j PUnit.unit s j)
    (d : Executes ans (discard (drawForSetup env .privateDrbg 32)) s j PUnit.unit m j)
    (e : Executes ans (discard (drawForSetup env .privateDrbg 32)) m j PUnit.unit l j) :
    (Rng.setup env cfg).run.runFrom ans i = (.done l, j) := by
  let p : Act Unit := do
    discard (drawForSetup env .publicDrbg 16)
    for _ in [:3] do discard (drawForSetup env .privateDrbg 32)
    for der in cfg.anchors do
      anchorDecodes (drawForSetup env .privateDrbg) (fun {_} _ => Spec.loops) der
  have h : Executes ans p Rng.empty i () l j := by
    unfold p
    refine seq first ?_
    refine seq (three b d e) ?_
    exact seq (anchors cfg.anchors plain) (ret ())
  unfold Executes at h
  unfold Rng.setup
  exact HostUse.bind_done (fun x => pure x.2) h

private theorem open_setup {w : Tape} {issue : Issuer} {rng : Rng}
    (h : (Rng.setup ⟨address,epoch⟩ (profile issue w.1.1).cfg).run.runFrom
      (gridHost epoch w.2 0) (fun op => if op = .clock then 1 else 0) =
        (.done rng, fun op => if op = .clock then 1 else 48)) :
    openClient issue w = (.done { cfg := (profile issue w.1.1).cfg, rng },48) := by
  let ans := gridHost epoch w.2 0
  let clock : Count := fun op => if op = .clock then 1 else 0
  let cfg := (profile issue w.1.1).cfg
  have now : HostComp.now.runFrom ans (fun _ => 0) = (epoch,clock) := by
    change (gridHost epoch w.2 0 .clock 0 / 10^9, clock) = _
    rw [grid_clock]
  let f : Nat → PartialComp Spec.TlsConn.State := fun t => do
    return {cfg, rng := ← Rng.setup ⟨address,t⟩ cfg}
  have out : ((liftM HostComp.now : PartialComp Nat) >>= f).run.runFrom ans (fun _ => 0) =
      (.done {cfg, rng}, fun op => if op = .clock then 1 else 48) := by
    rw [HostUse.bind_done _ (HostUse.lift_done now)]
    exact HostUse.bind_done (fun r => pure ({cfg,rng := r} : Spec.TlsConn.State)) h
  change counted (Spec.TlsConn.setup address cfg).run ans = _
  unfold Spec.TlsConn.setup counted
  change ( (((liftM HostComp.now : PartialComp Nat) >>= f).run.runFrom ans (fun _ => 0)).1,
    (((liftM HostComp.now : PartialComp Nat) >>= f).run.runFrom ans (fun _ => 0)).2 .randomByte) = _
  rw [out]
  rfl

/-- The complete original setup, including the clock query, the 16-byte
ticket draw, all three 32-byte cookie draws and Ed25519 trust loading.
Only the first draw requests host random bytes. -/
public theorem setup_draws (apart : ∀ s, Spec.Ed25519.publicKey s ≠ Spec.Ed25519.publicKey (derive s))
    (c : Bool) :
    openClient ca (sample c) =
      (.done {cfg := (profile ca (seed c)).cfg, rng := rng0 c}, 48) := by
  have plain : Plain ca := by
    unfold ca Example.issuer
    exact Direct.plain (Example.ca apart)
  exact open_setup (w := sample c) (issue := ca)
    (setup_seq (env := ⟨address,epoch⟩) (plain (seed c)) (setup_request (draw_ticket c))
      (fixed_request (draw_cookie1 c)) (fixed_request (draw_cookie2 c))
      (fixed_request (draw_cookie3 c)))

end TlsAuthentication.Witness.Site.SampleRun
