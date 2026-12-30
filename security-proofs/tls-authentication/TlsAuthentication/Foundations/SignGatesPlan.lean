module

public import TlsAuthentication.Foundations.SignObsBranch
public import TlsAuthentication.Foundations.SignGatesUniform
import all TlsAuthentication.Foundations.SignObsBranch
import all TlsAuthentication.Foundations.SignServiceRouting
import all TlsAuthentication.Foundations.SignServiceIndex
import all TlsAuthentication.Foundations.SignServiceTrace
import all TlsAuthentication.Foundations.SignGeneralScript
import all TlsAuthentication.Foundations.SignGeneralWires
import all TlsAuthentication.Foundations.SignGeneralQuestion
import all TlsAuthentication.Foundations.Service
import all TlsAuthentication.Targets.Game
import all TlsAuthentication.Targets.Adversary
import all TlsAuthentication.Experiment
import all Spec

/-! # Replacing service callbacks by a single public step and a reply continuation -/

namespace TlsAuthentication.Foundations.Signatures.Order.Observed
open Targets Circuit Authority.Lookup BitsTest
open Online (Supported live needed)

open Composition Experiment Targets.Recorder Spec.TlsConn Service
variable {Ω S A : Type} {g : Game Ω S A} {plan : ServicePlan S} {s : S}
  {p : PublicInput} {tape : Bytes} {pending : History} {prior : List ServerSend}
  {xs : List (Call × Result)} {world : World}
  {d : Deployment Ω S} {a : d.Attacker} {z : Advice d} {en : Enrollment Ω}
  {q : Resources} {ω : Ω} {x : Observation}


/-- A server call chooses its query before it sees the oracle response. -/
public abbrev PublicFn :=
  Nat → Bytes → Slot → Bytes → Slot × Oracle.Move × (Option Bytes → Bytes)

@[expose] public def questionPlan (f : PublicFn) (p : PublicInput) (tape : Bytes) :
    Script → (Nat → Slot) → Nat → Bits → Composition.Plan Call Result Oracle.Move
  | .stop, _, _, _ => .stop idle
  | .corrupt key next, slots, n, answers =>
    if n = 0 then .stop (reveal p key)
    else
      let out := decode answers
      questionPlan f p tape (next (out.1.getD [])) slots (n-1) out.2
  | .server id packet next, slots, n, answers =>
    let block := ServiceRun.chunk tape id
    let action := f id block (slots id) packet
    if n = 0 then .stop action.2.1
    else
      let out := decode answers
      let sent := action.2.2 out.1
      questionPlan f p tape (next sent) (ServiceRun.update slots id action.1) (n-1) out.2
  | .client cmd next, slots, n, answers =>
    if n = 0 then .stop idle
    else .ask cmd.call fun r =>
      if (cmd.call,r) = (Call.connect,Result.ret 1) then .stop idle
      else questionPlan f p tape (next r) slots (n-1) answers.tail

end TlsAuthentication.Foundations.Signatures.Order.Observed
