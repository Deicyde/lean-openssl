module

public import TlsAuthentication.Foundations.GenExecCompare
public import TlsAuthentication.Foundations.GenExecPlan
import all TlsAuthentication.Foundations.DrawDictionaryFlight
import all TlsAuthentication.Targets.Game
import all TlsAuthentication.Targets.Client
import all tls.Messages.ClientHello
import all tls.ClientComp
import all tls.Random

/-! # Fixing every independent input to a transcript player

For a candidate real run, put its recorded first draw in front of the
fixed suffix. Membership can be evaluated without the challenge. The
ideal event is exactly the set of challenge values in the resulting
slice, including the restrictions imposed by every later initial draw.
-/

namespace TlsAuthentication.Foundations.Generator.Machine
open Targets Composition Experiment Circuit Spec.TlsConn Spec.TlsClient Recorder.Progress
open Origins.ShareCases (replay)

variable {Ω S : Type} {d : Deployment Ω S} {plan : ServicePlan S} {en : Enrollment Ω}
  {q : Resources} {u v : Ω} {xs : List Reply} {n : Nat} {bs : Bytes} {a : d.Attacker}
open Signatures.Order.BitsTest

variable {Ξ : Type} {law : Law Ξ} {project : Ξ → Ω} {coins : Ξ → Bytes}
  {P : Ω → Prop} {ε : Rat} {depth base : Nat}
open Dictionary (nonce)

attribute [local irreducible] released Rng.setup

@[expose] public def Slice (d : Deployment Ω S) (plan : ServicePlan S) (en : Enrollment Ω)
    (q : Resources) (a : d.Attacker) (P : Ω → Prop) (z : Ω × Bytes) (u : Ω) : Prop :=
  P u ∧ ∃ xs right, Offered d q a u xs ∧
    Provided d plan en q z.1 (nonce d a u ++ z.2) right ∧
    ReplayInput.Same (Generator.sent d plan en u xs) right

public theorem slice_exact (env : Conditional.Environment d plan en q)
    (hv : d.law.support v) (len : bs.length = 32) (tail : Bytes) :
    Linked d plan en q a P v (bs ++ tail) ↔
      ∃ u, d.law.support u ∧ Slice d plan en q a P (v,tail) u ∧ nonce d a u = bs := by
  constructor
  · rintro ⟨_,right,⟨u,xs,hu,hp,off,rfl⟩,provided,same⟩
    have equal : nonce d a u = bs := by
      obtain ⟨_,view,last,t,b,w,done,cap,pref,demand⟩ := off
      obtain ⟨g,setup,rfl⟩ := provided
      rw [Dictionary.chosen env hu (a := a) (bs := Origins.firstRandom b)
        ⟨view,last,t,b,w,done,cap,rfl⟩,match_nonce env hu hv cap pref demand same,
        List.take_left' len]
    exact ⟨u,hu,⟨hp,xs,right,off,by rw [equal]; exact provided,same⟩,equal⟩
  rintro ⟨u,hu,⟨hp,xs,right,off,provided,same⟩,eq⟩
  rw [eq] at provided
  exact ⟨_,_,⟨u,xs,hu,hp,off,rfl⟩,provided,same⟩

/-- One ideal observation reconstructs both the initial private state
and the service's client-facing plan for the very same real execution. -/
public theorem linked_run (env : Conditional.Environment d plan en q)
    (hv : d.law.support v) (hit : Linked d plan en q a P v bs) :
    ∃ u view last t b w right hello path,
      d.law.support u ∧ P u ∧
      Composition.execute (spec d.address) (d.game.sample a u).input = .done view ∧
      Captured (Recorder.instrument Recorder.actual) d.address
        (d.game.sample a u) view last t b w ∧
      Provided d plan en q v bs right ∧ Origins.firstRandom b = bs.take 32 ∧
      rebuild right = some (hello,Wire.bytes b.clientHello) ∧
      Runs (buildClientHello (d.publicInput v).cfg)
        ((replay bs (schedule (d.publicInput v).cfg)).map Receipt.event)
        (hello,Wire.bytes b.clientHello) [] ∧
      offerPlan plan d.server.sign a.val en.signWidth right = some path ∧
      Composition.Branch path view.log none := by
  obtain ⟨_,_,⟨u,xs,hu,hp,⟨_,view,last,t,b,w,done,cap,pref,demand⟩,rfl⟩,
      ⟨g,setup,rfl⟩,same⟩ := hit
  obtain ⟨hello,built,_⟩ := rebuild_sent env hu cap pref demand
  obtain ⟨path,program,branch⟩ := plan_supplied env hu hv done demand same
  unfold rebuild at built
  rw [match_unpack env hu hv demand same] at built
  exact ⟨u,view,last,t,b,w,_,hello,path,hu,hp,done,cap,⟨g,setup,rfl⟩,
    match_nonce env hu hv cap pref demand same,built,
    ((rebuild_supplied env hv).mp built).2,program,branch⟩

end TlsAuthentication.Foundations.Generator.Machine
