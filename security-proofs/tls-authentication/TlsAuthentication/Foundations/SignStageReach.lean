module

public import TlsAuthentication.Foundations.SignStageHistory
public import TlsAuthentication.Foundations.DriverClear
import all TlsAuthentication.Foundations.FullRecording
import all TlsAuthentication.Foundations.SignSourceDispatch
import all TlsAuthentication.Targets.Records
import all TlsAuthentication.Targets.Transcript
import all TlsAuthentication.Targets.Game
import all TlsAuthentication.Targets.Adversary
import all TlsAuthentication.Experiment
import all TlsAuthentication.Composition
import all Spec

/-!
# At least two network instructions run before client acceptance

The clear server hello comes from bytes supplied to the memory BIO.
A successful connect therefore cannot be the only client API call.
Each disclosure or server request takes another network instruction.
-/

namespace TlsAuthentication.Foundations.Signatures.Order.Observed
open Targets Circuit Composition Experiment Spec.TlsConn Targets.Recorder
open Online (Supported live needed)

variable {Ω S : Type} {d : Deployment Ω S} {plan : ServicePlan S} {en : Enrollment Ω}
  {q : Resources} {a : d.Attacker} {z : Advice d} {x : Observation}
  {i : Nat} {r : Round} {f : Source.Frame S}

private theorem two_calls {last : Spec.TlsConn.State} {b : Wire} {w : Flight}
    (yes : (Call.connect,Result.ret 1) ∈ x.log) (bio : b.FromBIO x last w) :
    2 ≤ x.log.length := by
  obtain ⟨rest,clear⟩ := Progress.clear_stream bio
  cases log : x.log with
  | nil => rw [log] at yes; contradiction
  | cons pair tail =>
    cases tail with
    | cons _ _ => exact Nat.succ_le_succ (Nat.succ_le_succ (Nat.zero_le _))
    | nil =>
      rw [log,List.mem_singleton] at yes
      subst pair
      rw [Progress.clearStream,log] at clear
      change [] = b.inboundClear ++ rest at clear
      have empty := (List.append_eq_nil_iff.mp clear.symm).1
      rw [Wire.inboundClear] at empty
      have no := (List.append_eq_nil_iff.mp empty).2
      cases no

private theorem frames_cover (srv : Server S) (sc : Script) (s : S)
    (prior : List ServerSend) (pending : History) {log : List (Call × Result)} {world : World}
    {p : PublicInput} (rs : Program) (past : Bits) (script : Circuit.run p rs past = sc)
    (path : Branch ((Targets.compile srv sc s pending).plan prior) log world) :
    let fs := Source.frames srv sc s log past
    log.length ≤ fs.length ∧
      (log.length = fs.length → ∀ (i : Nat) (r : Round) (f : Source.Frame S), rs[i]? = some r → fs[i]? = some f →
        Source.control r f.past < 5) := by
  induction sc generalizing s prior pending log world rs past with
  | stop =>
    rw [Targets.compile,Schedule.plan] at path
    cases path
    exact ⟨Nat.le_refl _,fun _ _ _ _ _ h => by cases h⟩
  | client cmd next ih =>
    cases rs with
    | nil => rw [Circuit.run] at script; contradiction
    | cons r rs =>
      obtain ⟨tag,cont⟩ := Source.client_run script
      rw [Targets.compile,Schedule.plan] at path
      cases path with
      | @ask _ _ reply tail w more =>
        dsimp only at more ⊢
        rw [Source.frames]
        split at more
        · rename_i accepted
          rw [ite_eq_left (Or.inr accepted)]
          cases more
          refine ⟨Nat.le_refl _,?_⟩
          rintro _ (_|j) _ _ hr hf
          · cases hr; cases hf; exact tag
          simp at hf
        rename_i rejected
        rw [ite_eq_right (by simp [rejected])]
        obtain ⟨le,all⟩ := ih reply s (prior ++ sends pending) [] rs _ (cont reply) more
        refine ⟨Nat.succ_le_succ le,?_⟩
        rintro eq (_|j) _ _ hr hf
        · cases hr; cases hf; exact tag
        exact all (Nat.succ.inj eq) j _ _ hr hf
  | corrupt key next ih =>
    cases rs with
    | nil => rw [Circuit.run] at script; contradiction
    | cons r rs =>
      obtain ⟨_,_,cont⟩ := Source.corrupt_run script
      rw [Targets.compile] at path
      dsimp only
      rw [Source.frames]
      have le := (ih _ s prior _ rs _ (cont _) path).1
      exact ⟨Nat.le_succ_of_le le,fun eq => (Nat.ne_of_lt (Nat.lt_succ_of_le le) eq).elim⟩
  | server id packet next ih =>
    cases rs with
    | nil => rw [Circuit.run] at script; contradiction
    | cons r rs =>
      obtain ⟨_,_,_,cont⟩ := Source.server_run script
      obtain ⟨mid,reply,entries,recv⟩ :
          ∃ mid reply entries, srv.receive s id packet = (mid,reply,entries) := ⟨_,_,_,rfl⟩
      rw [Targets.compile,recv] at path
      dsimp only
      rw [Source.frames,recv]
      have le := (ih reply mid prior (pending ++ entries) rs _ (cont _) path).1
      exact ⟨Nat.le_succ_of_le le,fun eq => (Nat.ne_of_lt (Nat.lt_succ_of_le le) eq).elim⟩

public theorem supported_log (env : Conditional.Environment d plan en q)
    (u : Supported d plan q a z)
    (done : execute (spec d.address) (d.game.sample a u.val).input = .done x) :
    2 ≤ x.log.length := by
  obtain ⟨ω,hw,_,_,view,run,yes,_,last,t,b,w,cap,_⟩ := u
  cases Spec.Partial.done.inj (done.symm.trans run)
  obtain ⟨sent,world⟩ := (acceptance_iff (p := (d.game.sample a ω).schedule) (past := [])
    (execute_iff.mp done).1).mpr yes
  have bio := (actual_recording d env.clock env.framing).records a ω x sent last t b w
    hw run world cap
  exact two_calls yes bio

public theorem two_frames (env : Conditional.Environment d plan en q)
    (u : Supported d plan q a z)
    (done : execute (spec d.address) (d.game.sample a u.val).input = .done x) :
    2 ≤ (Source.positions d a u.val x).length := by
  have le := frames_cover d.server (d.game.script a u.val) (d.initial u.val) [] []
    (p := d.publicInput u.val) a.val (initialBits (d.publicInput u.val)) rfl (execute_iff.mp done).1
  exact Nat.le_trans (supported_log env u done) le.1

private theorem present_of_length (u : Supported d plan q a z)
    (done : execute (spec d.address) (d.game.sample a u.val).input = .done x)
    (lt : i < (Source.positions d a u.val x).length) : ∃ past, presentAt i u = some past := by
  rw [presentAt_eq i u done,List.getElem?_eq_getElem lt]
  exact ⟨_,rfl⟩

public theorem second_present (env : Conditional.Environment d plan en q)
    (u : Supported d plan q a z) : ∃ past, presentAt 1 u = some past := by
  obtain ⟨_,done,_⟩ := u.property.2.2.2
  exact present_of_length u done (two_frames env u done)

public theorem third_present (env : Conditional.Environment d plan en q)
    (u : Supported d plan q a z) (contact : BitsTest.Contact i u) :
    ∃ past, presentAt 2 u = some past := by
  obtain ⟨v,r,f,done,hr,hf,active⟩ := contact
  have cover := frames_cover d.server (d.game.script a u.val) (d.initial u.val) [] []
    (p := d.publicInput u.val) a.val (initialBits (d.publicInput u.val)) rfl (execute_iff.mp done).1
  apply present_of_length u done
  apply Nat.lt_of_le_of_lt (supported_log env u done)
  apply Nat.lt_of_le_of_ne cover.1
  intro eq
  have small := cover.2 eq i r f hr hf
  rcases active with ⟨tag,_⟩ | ⟨tag,_⟩ <;> omega

end TlsAuthentication.Foundations.Signatures.Order.Observed
