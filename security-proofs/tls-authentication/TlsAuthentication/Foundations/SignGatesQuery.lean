module

public import TlsAuthentication.Foundations.SignGatesRun
public import TlsAuthentication.Foundations.SignObsInput
import all TlsAuthentication.Foundations.SignObsInput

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

/-! # The live question with no signing callback or private service key -/

namespace TlsAuthentication.Foundations.Signatures.Order.Observed
open Targets Circuit Authority.Lookup BitsTest
open Online (Supported live needed)

variable {Ω S : Type} {d : Deployment Ω S} {plan : ServicePlan S} {en : Enrollment Ω}
  {q : Resources} {a : d.Attacker} {z : Advice d} {depth base width : Nat}

variable {A : Type} {src : A → Bits} {m : A → Oracle.Move} {idx : A → Nat} {code : Code}

variable {row : A → Supported d plan q a z} {i : Nat}
open Composition Experiment Targets.Recorder

open Spec.TlsConn

open Authority.Machine (Components Responds)
variable {codes : Components}

@[expose] public def queryWith (addr : Vector UInt8 4) (l : Limits) (codes : Components) (slots : Nat)
    (program : Program) (tape : Bytes) (grid : Grid l) (q : Resources) (i : Nat)
    (bits : Bits) : Oracle.Move :=
  match ServiceRun.readPublic bits with
  | none => idle
  | some p =>
    fromResult q (runComponents addr l codes slots program tape grid p i bits)

public theorem queryWith_exact (env : Conditional.Environment d plan en q) (ex : Responds codes.exchange)
    (routes : RoutesAtVisits d plan codes) (hi : i < a.val.length)
    (u : Supported d plan q a z) :
    let m := queryWith d.address d.limits codes plan.slots a.val z.1 z.2 q i (live i u)
    Online.Compact q m ∧ Source.Same (d.publicInput u.val) m (needed i u) := by
  have read := ServiceRun.read_live env i u
  have size := Online.question_size env hi u
  obtain ⟨ω,hw,hit⟩ := u
  have cell := hit
  obtain ⟨adv,_,x,run,yes,_,last,t,b,w,cap,_,_⟩ := hit
  have recd : Recorded d plan a z ω x w := ⟨hw,adv,run,yes,last,t,b,cap⟩
  obtain ⟨v,done,_,same,_⟩ := executed_components env ex routes hw adv (reference env hw adv run cap).1 i
  dsimp only
  rw [queryWith,read]
  dsimp only
  have tape := Synthesis.tape_eq i cell run
  rw [live,tape,done,fromResult]
  apply ServiceRun.clipped_same (directory_length env.cost hw) _ size
  rw [needed,live,tape,policy_eq env recd,unpad hi]
  exact same

@[expose] public noncomputable def queriesWith (codes : Components) (row : A → Supported d plan q a z) (i : Nat) :=
  queryWith d.address d.limits codes plan.slots a.val z.1 z.2 q i ∘ live i ∘ row

public theorem queryWith_head (env : Conditional.Environment d plan en q) (ex : Responds codes.exchange)
    (routes : RoutesAtVisits d plan codes) (hi : i < a.val.length)
    (easy : Testable depth base (live i ∘ row) (controls q (queriesWith codes row i))) :
    Head row i depth base :=
  ServiceRun.observed_head (moves := queriesWith codes row i) (fun u => queryWith_exact env ex routes hi (row u)) easy

end TlsAuthentication.Foundations.Signatures.Order.Observed
