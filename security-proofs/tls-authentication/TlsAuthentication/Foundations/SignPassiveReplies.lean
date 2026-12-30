module

public import TlsAuthentication.Foundations.SignSourceChain
public import TlsAuthentication.Foundations.DrawPart
import all TlsAuthentication.Foundations.DrawPart
import all TlsAuthentication.Foundations.CaptureRun
import all TlsAuthentication.Foundations.CaptureProof
import all TlsAuthentication.Targets.Client
import all tls.Connection
import all tls.Connection.State
import all Spec
import all HostComp
import all Partial

/-!
# Which client replies follow directly from the network request?

Before the first connect, all three passive commands have determined
results. A feed, a zero-length drain, or getError on a positive return
keeps this property after any number of connects. The proof uses the
logged evaluation of the pinned client.
-/

namespace TlsAuthentication.Foundations.Signatures.Order.Passive
open Targets Targets.Recorder Composition Experiment Spec.TlsConn Witness

@[expose] public def universal : Call → Prop
  | .bioWrite _ => True
  | .bioRead 0 => True
  | .getError ret => 0 < ret
  | _ => False

@[expose] public def known (fresh : Prop) (call : Call) : Prop :=
  call ≠ .connect ∧ (fresh ∨ universal call)

@[expose] public def Correct : Prop → List (Call × Result) → Prop
  | _, [] => True
  | fresh, (q,r) :: tail =>
    (known fresh q → beforeResult q = r) ∧ Correct (fresh ∧ q ≠ .connect) tail

private theorem always {addr : Vector UInt8 4} {host : Spec.Host} {i : Nat}
    {s t : Spec.TlsConn.State} {r : Result} (c : Command)
    (h : universal c.call) (run : stepAt (spec addr) host i s c.call = .done (t,r)) :
    beforeResult c.call = r := by
  cases c with
  | connect => exact False.elim h
  | feed bs => rw [Command.call,Bio.feed] at run; cases run; rfl
  | drain n =>
    cases n with
    | zero => rw [Command.call,Bio.drain_zero] at run; cases run; rfl
    | succ n => exact False.elim h
  | getError ret =>
    change 0 < ret at h
    have eq : stepAt (spec addr) host i s (.getError ret) =
        .done (s, .ret (errorCode s ret)) := rfl
    rw [Command.call,eq] at run
    cases run
    simp only [Command.call,beforeResult,errorCode,ite_eq_left h]

private theorem logged {addr : Vector UInt8 4} {host : Spec.Host} {i : Nat}
    {s last : Spec.TlsConn.State} {xs : List (Call × Result)}
    {tr : Trace} {fresh : Prop} (cfg : Config)
    (cmds : ∀ q ∈ xs.map Prod.fst, ∃ c : Command, q = c.call)
    (init : fresh → core s = {cfg,rng := s.rng} ∧ s.transport.output = [])
    (run : Logged (instrument Recorder.actual) addr host i s xs last tr) :
    Correct fresh xs := by
  induction run generalizing fresh with
  | nil => exact True.intro
  | @cons i s q r mid chunk later last rest original _ _ _ _ _ _ ih =>
    obtain ⟨c,rfl⟩ := cmds q List.mem_cons_self
    have more := fun q (m : q ∈ later.map Prod.fst) => cmds q (List.mem_cons_of_mem _ m)
    rw [Correct]
    constructor
    · rintro ⟨pass,h|all⟩
      · exact beforeReply c (init h).1 (init h).2 pass original
      · exact always c all original
    apply ih more
    rintro ⟨h,pass⟩
    obtain ⟨same,_,out⟩ := passive c pass original
    have rng : mid.rng = s.rng := by
      have eq := congrArg Spec.TlsConn.State.rng same
      exact eq
    exact ⟨by rw [same,rng,(init h).1],(List.append_eq_nil_iff.mp (out.trans (init h).2)).2⟩

public theorem correct {addr : Vector UInt8 4} {sample : Sample}
    {x : Observation} {last : Spec.TlsConn.State} {t : Trace} {b : Wire} {w : Flight}
    (run : execute (spec addr) sample.input = .done x)
    (cap : Captured (instrument Recorder.actual) addr sample x last t b w) : Correct True x.log := by
  obtain ⟨_,_,⟨s,init,log⟩,_⟩ := cap
  have cmds := Bridge.schedule_calls (p := sample.schedule) (past := []) (execute_iff.mp run).1
  obtain ⟨rng,rfl⟩ := started (x := sample) init
  exact logged sample.config cmds (fun _ => ⟨rfl,rfl⟩) log

end TlsAuthentication.Foundations.Signatures.Order.Passive
