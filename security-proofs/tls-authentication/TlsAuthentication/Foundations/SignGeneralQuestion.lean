module

public import TlsAuthentication.Foundations.SignGeneralSchedule
import all TlsAuthentication.Foundations.ReplayServerStep
import all TlsAuthentication.Foundations.Service
import all tls.Wire
import all tls.Wire.Presentation
import all tls.Messages.Session

/-!
# A service operation as a signing-game move

The public request is determined before looking at the signing tape.
A registered directory supplies the handle and the actual client scheme
gives one of the supported signing tags. The same move works on a
successful or failed signature. Both consume a block.
-/

namespace TlsAuthentication.Foundations.Signatures.Order
open Targets Experiment Service Circuit Spec.TlsConn Spec.TlsClient Spec.Tlsext
open scoped Classical

variable {Ω S : Type} {d : Deployment Ω S} {plan : ServicePlan S}
  {en : Enrollment Ω} {ω : Ω} {s mid : S} {id i : Nat} {packet reply : Bytes}
  {entries h : History} {coins : Nat → Bytes}

@[expose] public def idle : Oracle.Move := ⟨7,0,[],[]⟩

@[expose] public def HasKey (p : PublicInput) (k : Key) (n : Nat) : Prop :=
  ∃ g, p.directory[n]? = some g ∧ g.key = k

@[expose] public noncomputable def handle (p : PublicInput) (k : Key) : Nat :=
  if yes : ∃ n, HasKey p k n then Classical.choose yes else 0

public theorem handle_ok {p : PublicInput} {k : Key}
    (owned : ∃ g ∈ p.directory, g.key = k) : HasKey p k (handle p k) := by
  obtain ⟨g,mem,eq⟩ := owned
  obtain ⟨n,hn,found⟩ := List.mem_iff_getElem.mp mem
  have active : ∃ n, HasKey p k n :=
    ⟨n,g,(List.getElem?_eq_getElem hn).trans (congrArg some found),eq⟩
  rw [handle,dite_eq_left active]
  exact Classical.choose_spec active

/-- All inputs are public or part of the fixed independent advice.
The server's private credential and signing blocks are absent. -/
@[expose] public noncomputable def instruction (plan : ServicePlan S) (p : PublicInput)
    (id : Nat) (slot : Slot) (tape : Bytes) : Option Oracle.Move := do
  let .issue draft := plan.choose p id slot | none
  let offer ← clientHelloMessage (Wire.bytes draft.offer)
  let client ← (offeredShares offer).find? (fun k => k.group == draft.group)
  let (share,_) ← Channel.serverExchange draft.group client.key_exchange.items
    ((tape.drop 32).take (Channel.serverWidth draft.group))
  let hello := plan.hello p slot draft (tape.take 32) share
  let sh ← serverHelloOf (Wire.bytes hello.toHandshake)
  let suite ← Spec.Tls13.cipherSuiteOf? sh.cipher_suite
  return ⟨tag draft.algorithm,handle p draft.key,signingInput slot draft hello suite,[]⟩

/-- The guard is a predicate solely on public service state and
ephemerals. It intentionally excludes early rejection and the reserved
ServerHello random. -/
@[expose] public noncomputable def question (srv : Server S) (plan : ServicePlan S)
    (s : S) (id : Nat) (packet : Bytes) : Oracle.Move :=
  if Reads srv plan s id packet then
    (instruction plan (plan.profile s) id (prepared plan s id packet)
      (srv.ephemeral s id)).getD idle
  else idle

@[expose] public def response : History → Bits
  | .sign op :: _ => true :: octets op.output
  | _ => [false]

public theorem idle_response {srv : Server S} (act : plan.Step srv s id packet mid reply entries)
    (none : ¬ Reads srv plan s id packet) : entries = [] := by
  unfold ServicePlan.Step at act
  split at act
  · rename_i active
    have chosen := act.2.2.2.2.2
    split at chosen
    · exact chosen.2.1
    · exact chosen.2.1
    · exact chosen.2.2.1
    rename_i draft eq
    obtain ⟨_,_,_,offer,client,sel,reached⟩ := chosen
    split at reached
    · exact reached.2
    rename_i share shared ex
    split at reached
    · exact reached.2
    rename_i ordinary
    exact (none ⟨active.1,active.2,draft,offer,client,share,shared,eq,sel,ex,ordinary⟩).elim
  · exact act.2.2

public theorem asked (reg : Registered d en) (hw : d.law.support ω)
    (profile : plan.profile s = d.publicInput ω)
    (credential : d.server.credential s = d.server.credential (d.initial ω))
    (act : plan.Step d.server s id packet mid reply entries)
    (logged : entries ⊆ h)
    (read : Reads d.server plan s id packet)
    (within : i < plan.slots) (tape : coins i = plan.signCoins s id) :
    Answer d.server (d.initial ω) (d.publicInput ω) h coins plan.slots i
      (question d.server plan s id packet) (i+1) (response entries) := by
  rw [question,ite_eq_left read]
  obtain ⟨hi,active,draft,offer,client,share,shared,chosen,select,exchange,ordinary⟩ := read
  unfold ServicePlan.Step at act
  rw [ite_eq_left ⟨hi,active⟩] at act
  have branch := act.2.2.2.2.2
  unfold prepared at chosen
  rw [chosen] at branch
  obtain ⟨_,_,registered,other,entry,sel,sent⟩ := branch
  obtain ⟨rfl,rfl⟩ := ReplayServer.selected_unique select sel
  rw [exchange] at sent
  dsimp only at sent
  rw [ite_eq_right ordinary] at sent
  obtain ⟨suite,neg,signed⟩ := sent
  obtain ⟨_,_,sh,_,hello,_,_,_,_,_,_,_,_,pick,_⟩ := neg
  obtain ⟨_,offerEq,_,_,_,_,clientEq,_,supported,legal,_⟩ := select
  have tagOK := tag_correct supported legal
  have algo : tag draft.algorithm ≠ 6 := by
    intro bad
    rw [bad] at tagOK
    cases tagOK
  let msg := signingInput (prepared plan s id packet) draft
    (plan.hello (plan.profile s) (prepared plan s id packet) draft
      ((d.server.ephemeral s id).take 32) share) suite
  have command : instruction plan (plan.profile s) id (prepared plan s id packet)
      (d.server.ephemeral s id) = some ⟨tag draft.algorithm,
        handle (plan.profile s) draft.key,msg,[]⟩ := by
    unfold instruction
    simp only [prepared,chosen,offerEq,Option.bind_eq_bind,Option.bind_some,clientEq,
      exchange,hello,pick]
    rfl
  rw [command,Option.getD_some]
  obtain ⟨g,mem,key,_⟩ := registered
  have present := handle_ok (p := plan.profile s) (k := draft.key) ⟨g,mem,key⟩
  rw [profile] at mem present
  obtain ⟨grant,lookup,key'⟩ := present
  obtain ⟨sk,skEq,_⟩ := reg.ownership ω hw g mem
  rw [key] at skEq
  have handleEq := congrArg (fun p => handle p draft.key) profile
  rw [handleEq]
  rw [credential,skEq] at signed
  simp only [Option.bind_some] at signed
  split at signed
  · rename_i failed
    rw [signed.2]
    simp only [response]
    refine .failed _ (fun st count => ?_)
    change d.server.sign sk draft.algorithm msg (plan.signCoins s id) = none at failed
    simp [query,lookup,key',skEq,algo,tagOK,count,Nat.not_le.mpr within,tape,failed]
  · obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,log⟩ := signed
    rw [log] at logged ⊢
    exact .sign grant _ lookup key' tagOK rfl (logged List.mem_cons_self) within tape

end TlsAuthentication.Foundations.Signatures.Order
