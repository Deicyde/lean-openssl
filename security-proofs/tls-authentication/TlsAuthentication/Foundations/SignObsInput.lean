module

public import TlsAuthentication.Foundations.SignObsExecute
public import TlsAuthentication.Foundations.SignRunPublic
public import TlsAuthentication.Foundations.SignRunHead
import all TlsAuthentication.Foundations.SignOnline
import all TlsAuthentication.Foundations.SignGeneralScript
import all TlsAuthentication.Foundations.SignGeneralQuestion
import all TlsAuthentication.Foundations.SignObsFields
import all TlsAuthentication.Foundations.SignObsCompile
import all TlsAuthentication.Foundations.SignRunDispatch
import all TlsAuthentication.Foundations.AuthGeneralUniform
import all TlsAuthentication.Foundations.AuthGeneralTransfer
import all TlsAuthentication.Foundations.SignSynthesisRound
import all TlsAuthentication.Foundations.SignGeneralWires
import all TlsAuthentication.Foundations.SignGeneralDialogue
import all TlsAuthentication.Foundations.SignGeneralScript
import all TlsAuthentication.Foundations.SignGeneralPolicy
import all TlsAuthentication.Foundations.Randomness
import all TlsAuthentication.Targets.Game
import all TlsAuthentication.Targets.Adversary
import all TlsAuthentication.Experiment
import all TlsAuthentication.Composition
import all Spec
import all tls.Connection.State
import all tls.Connection
import all HostComp
import all Partial

/-! # From a live signing-game input to the actual next question

The decoder reads the public packet and prior answers from the same
input. The two advice fields stay fixed across the entire experiment.
Only positions that actually fit in the program are queried.
-/

namespace TlsAuthentication.Foundations.Signatures.Order.Observed
open Targets Circuit Authority.Lookup BitsTest
open Online (Supported live needed)

variable {Ω S : Type} {d : Deployment Ω S} {plan : ServicePlan S} {en : Enrollment Ω}
  {q : Resources} {a : d.Attacker} {z : Advice d} {depth base width : Nat}

variable {A : Type} {src : A → Bits} {m : A → Oracle.Move} {idx : A → Nat} {code : Code}

variable {row : A → Supported d plan q a z} {i : Nat}
open Composition Experiment Targets.Recorder

open Spec.TlsConn

@[expose] public def fromResult (q : Resources) : Spec.Partial ResultView → Oracle.Move
  | .loops => idle
  | .done v => ServiceRun.clipped q v.world

@[expose] public def query (addr : Vector UInt8 4) (l : Limits) (plan : ServicePlan S)
    (program : Program) (tape : Bytes) (grid : Grid l) (q : Resources) (i : Nat)
    (bits : Bits) : Oracle.Move :=
  match ServiceRun.readPublic bits with
  | none => idle
  | some p =>
    fromResult q (runPublic addr l plan program tape grid p i bits)

private theorem unpad {ω : Ω} {x : Observation} {w : Flight} (hi : i < a.val.length) :
    target d plan a ω x w i = nextMove (actualRows d plan a ω x) idle i := by
  have len := calls_length (plan := plan) a ω x
  have ex : ∃ row, (calls d plan a ω x)[i]? = some row :=
    ⟨_,List.getElem?_eq_getElem (by omega)⟩
  obtain ⟨row,h⟩ := ex
  rw [target,nextMove,nextMove,h]
  unfold calls at h
  by_cases inside : i < (actualRows d plan a ω x).length
  · rw [List.getElem?_append_left inside] at h
    rw [h]
    rfl
  rw [List.getElem?_append_right (by omega)] at h
  have eq := (List.mem_replicate.mp (List.mem_of_getElem? h)).2
  rw [List.getElem?_eq_none (by omega),eq]
  rfl

public theorem query_exact (env : Conditional.Environment d plan en q) (hi : i < a.val.length)
    (u : Supported d plan q a z) :
    let m := query d.address d.limits plan a.val z.1 z.2 q i (live i u)
    Online.Compact q m ∧ Source.Same (d.publicInput u.val) m (needed i u) := by
  have read := ServiceRun.read_live env i u
  have size := Online.question_size env hi u
  obtain ⟨ω,hw,hit⟩ := u
  have cell := hit
  obtain ⟨adv,_,x,run,yes,_,last,t,b,w,cap,_,_⟩ := hit
  have recd : Recorded d plan a z ω x w := ⟨hw,adv,run,yes,last,t,b,cap⟩
  obtain ⟨v,done,_,same,_⟩ := executed env hw adv (reference env hw adv run cap).1 i
  dsimp only
  rw [query,read]
  dsimp only
  have tape := Synthesis.tape_eq i cell run
  rw [live,tape,done,fromResult]
  apply ServiceRun.clipped_same (directory_length env.cost hw) _ size
  rw [needed,live,tape,policy_eq env recd,unpad hi]
  exact same

@[expose] public noncomputable def queries (row : A → Supported d plan q a z) (i : Nat) :=
  query d.address d.limits plan a.val z.1 z.2 q i ∘ live i ∘ row

@[expose] public def controls (q : Resources) (moves : A → Oracle.Move) :=
  columns q moves (fun u => (moves u).index)

public theorem query_head (env : Conditional.Environment d plan en q) (hi : i < a.val.length)
    (easy : Testable depth base (live i ∘ row) (controls q (queries row i))) :
    Head row i depth base :=
  ServiceRun.observed_head (moves := queries row i) (fun u => query_exact env hi (row u)) easy

end TlsAuthentication.Foundations.Signatures.Order.Observed
