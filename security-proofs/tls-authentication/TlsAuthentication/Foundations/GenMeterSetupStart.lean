module

public import TlsAuthentication.Foundations.GenMeterSetupAnchors
public import TlsAuthentication.Foundations.GenMeterCore
import all TlsAuthentication.Foundations.GenMeterSetupAnchors
import all TlsAuthentication.Foundations.Meter
import all TlsAuthentication.Witness.SetupMeter
import all Init.Data.Range.Basic
import all tls.Random
import all HostComp
import all Partial

/-!
# The metered startup prefix

Run the initial public draw from the empty state. The three private
draws then execute without further host calls. Account for all four
requests before processing any trust anchors.
-/

namespace TlsAuthentication.Foundations.Generator.Machine.SetupProof
open Targets Spec Spec.TlsConn Witness.HostUse

attribute [local irreducible] Rng.draw
variable {env : Env} {host : Answers} {r s t g : Rng} {c e : Count} {bytes : Bytes}
  {α β : Type}

private def Executes (host : Answers) (c : Count) (start : Rng × Nat)
    (p : SetupProof.Action α) (v : α) (finish : Rng × Nat) (e : Count) : Prop :=
  (p.run start).run.runFrom host c = (.done (v,finish),e)

private theorem seq {start mid finish : Rng × Nat} {p : SetupProof.Action α}
    {f : α → SetupProof.Action β} {v : α} {w : β} {d : Count}
    (left : Executes host c start p v mid d)
    (right : Executes host d mid (f v) w finish e) :
    Executes host c start (p >>= f) w finish e :=
  (bind_done (x := p.run start) (fun (x,y) => (f x).run y) left).trans right

private theorem discard_step {src : RandomSource} {n : Nat} (fee : Nat)
    (raw : (r.draw env src n).run.runFrom host c = (some (bytes,s),e)) :
    Executes host c (r,fee) (discard (Meter.draw env src n))
      PUnit.unit (s,fee+1+n) e :=
  bind_done (x := (Meter.draw env src n).run (r,fee))
    (fun (_, state) => pure (PUnit.unit,state)) (counted fee raw)

private def cookie (env : Env) (_ : Nat) (_ : PUnit) : SetupProof.Action (ForInStep PUnit) := do
  discard (Meter.draw env .privateDrbg 32)
  pure (ForInStep.yield PUnit.unit)

private def loop (env : Env) (i : Nat) : SetupProof.Action PUnit :=
  Std.Legacy.Range.forIn'.loop [:3] (fun j _ => cookie env j) PUnit.unit i
    (by change (i-0)%1 = 0; omega) (Nat.zero_le _)

private theorem next_loop {fee : Nat} {i : Nat} (lt : i < 3)
    (step : (r.draw env .privateDrbg 32).run = .pure (some (bytes,s)))
    (more : Executes host c (s,fee+1+32) (loop env (i+1)) PUnit.unit (g,116) c) :
    Executes host c (r,fee) (loop env i) PUnit.unit (g,116) c := by
  have raw : (r.draw env .privateDrbg 32).run.runFrom host c = (some (bytes,s),c) := by
    rw [step,HostComp.runFrom]
  have one : Executes host c (r,fee) (cookie env i PUnit.unit)
      (.yield PUnit.unit) (s,fee+1+32) c :=
    seq (discard_step fee raw) (by rfl)
  have more_lt : i < ([:3] : Std.Legacy.Range).stop := lt
  rw [loop,Std.Legacy.Range.forIn'.loop.eq_def,dite_eq_left more_lt]
  exact seq one more

private theorem three {a b d : Bytes}
    (first : (r.draw env .privateDrbg 32).run = .pure (some (a,s)))
    (second : (s.draw env .privateDrbg 32).run = .pure (some (b,t)))
    (third : (t.draw env .privateDrbg 32).run = .pure (some (d,g))) :
    Executes host c (r,17) (forIn [:3] PUnit.unit (cookie env)) PUnit.unit (g,116) c := by
  change Executes host c (r,17) (loop env 0) PUnit.unit (g,116) c
  refine next_loop (by decide) first (next_loop (by decide) second (next_loop (by decide) third ?_))
  have stop : ¬3 < ([:3] : Std.Legacy.Range).stop := by decide
  rw [show 0+1+1+1 = 3 from rfl,loop,Std.Legacy.Range.forIn'.loop.eq_def,dite_eq_right stop]
  rfl

private theorem start (env : Env) (host : Answers) :
    ∃ g c, Executes host (fun _ => 0) (Rng.empty,0)
      (discard (Meter.draw env .publicDrbg 16)) PUnit.unit (g,17) c ∧
      ∃ t, Executes host c (g,17) (forIn [:3] PUnit.unit (cookie env)) PUnit.unit (t,116) c ∧
        Stable env.now t 116 := by
  obtain ⟨_,_,_,_,r,s,t,g,c,first,a,b,d,ok⟩ := stable_start env host
  exact ⟨r,c,discard_step 0 first,g,three a b d,ok⟩

end TlsAuthentication.Foundations.Generator.Machine.SetupProof
