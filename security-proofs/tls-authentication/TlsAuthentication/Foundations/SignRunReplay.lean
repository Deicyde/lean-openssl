module

public import TlsAuthentication.Foundations.SignRunPrefix
import all TlsAuthentication.Foundations.SignSourceActual
import all TlsAuthentication.Foundations.SignServiceActual
import all TlsAuthentication.Foundations.SignServiceTrace
import all TlsAuthentication.Foundations.SignOnline
import all TlsAuthentication.Foundations.SignSynthesisRound
import all TlsAuthentication.Targets.Game
import all TlsAuthentication.Targets.Adversary
import all Spec

/-!
# Pointwise signing-game equivalence at a service position

Read all prior service requests from the current public network tape.
Append the current request, then evaluate the per-slot interpreter
using the independently fixed ephemeral bytes. No private service
state, future request or observed answer to this query is an argument.
-/
namespace TlsAuthentication.Foundations.Signatures.Order.ServiceRun
open Targets Circuit Composition Experiment Spec.TlsConn Source Online

variable {Ω S : Type} {d : Deployment Ω S} {a : d.Attacker} {ω : Ω} {x : Observation}
  {i : Nat} {f : Frame S} {r : Round} {plan : ServicePlan S}
  {q : Resources} {en : Enrollment Ω} {z : Advice d}

@[expose] public def current (r : Round) (past : Bits) : Request :=
  (index r past,packet r past)

/-- Direct interface to a compiler that has already recovered the
earlier service requests from the network program. -/
@[expose] public def askFrom (plan : ServicePlan S) (p : PublicInput) (tape : Bytes)
    (prior : List Request) (now : Request) : Oracle.Move :=
  (interpret plan p tape (prior ++ [now]))[prior.length]?.getD idle

/-- Only the current frame's public tape is needed. The program is
inspected at the earlier positions, with the present round explicit. -/
@[expose] public def askAt (plan : ServicePlan S) (p : PublicInput) (tape : Bytes)
    (program : Program) (i : Nat) (r : Round) (past : Bits) : Oracle.Move :=
  askFrom plan p tape (requestsBefore program i (initialBits p) past) (current r past)

public theorem frame_move (env : Conditional.Environment d plan en q)
    (hw : d.law.support ω) (round : a.val[i]? = some r)
    (position : (positions d a ω x)[i]? = some f) (server : control r f.past = 5) :
    Same (d.publicInput ω)
      (askAt plan (d.publicInput ω) (ephemeralTape d plan ω) a.val i r f.past)
      (question d.server plan f.state (index r f.past) (packet r f.past)) := by
  obtain ⟨before,reply,after,cut,prior⟩ := request_split plan round position server
  let now := current r f.past
  let m := question d.server plan f.state now.1 now.2
  let row : Request × Row := (now,m,reply)
  let service := serviceRows d.server plan (d.game.script a ω) (d.initial ω) x.log
  change service = before ++ row :: after at cut
  have found : service[before.length]? = some row := by rw [cut]; simp
  obtain ⟨move,eq,same,_⟩ := actual_service env.server env.registry.handles env.coins hw a x
    before.length row found
  have exactInputs : (service.take (before.length+1)).map Prod.fst =
      before.map Prod.fst ++ [now] := by
    rw [cut,List.take_append]
    simp [row]
    exact List.take_of_length_le (by simp)
  rw [askAt,askFrom,← prior,List.length_map]
  change Same _ ((interpret plan _ _ (before.map Prod.fst ++ [now]))[before.length]?.getD _) _
  rw [← exactInputs,eq]
  exact same

private theorem step_question {m : Oracle.Move} {reply : Bits}
    (step : Source.Step d.server plan (d.publicInput ω) (d.initial ω) r f (m,reply))
    (server : control r f.past = 5) :
    m = question d.server plan f.state (index r f.past) (packet r f.past) := by
  cases step with
  | client small => omega
  | reveal _ tag _ => omega
  | server _ => rfl

/-- The network tape and the signing tape have different encodings.
The computed move agrees with the required live query up to directory
aliases on every supported execution reaching a server instruction. -/
public theorem server_needed (env : Conditional.Environment d plan en q)
    (u : Supported d plan q a z)
    (done : execute (spec d.address) (d.game.sample a u.val).input = .done x)
    (round : a.val[i]? = some r) (position : (positions d a u.val x)[i]? = some f)
    (server : control r f.past = 5) :
    Same (d.publicInput u.val)
      (askAt plan (d.publicInput u.val) z.1 a.val i r f.past) (needed i u) := by
  have correct := frame_move env u.property.1 round position server
  have eph : ephemeralTape d plan u.val = z.1 := (Prod.mk.inj u.property.2.1).1
  obtain ⟨_,step,_,_⟩ := Source.actual env u.property.1 u.property.2 done round position
  rw [needed,live,Synthesis.tape_eq _ u.property.2 done]
  rw [eph,← step_question step server] at correct
  exact correct

end TlsAuthentication.Foundations.Signatures.Order.ServiceRun
