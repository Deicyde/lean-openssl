module

public import TlsAuthentication.Foundations.SessionAttemptsFlight
import all TlsAuthentication.Foundations.SessionCutService
import all TlsAuthentication.Foundations.OriginsSlots
import all TlsAuthentication.Foundations.OriginsWire
import all TlsAuthentication.Foundations.OriginsEmit
import all TlsAuthentication.Foundations.Channel
import all TlsAuthentication.Witness.ClientRecords
import all TlsAuthentication.Targets.Game
import all tls.Messages.Session
import all tls.Records.Output
import all tls.Wire

/-!
# Selecting the service reply using only slot numbers and public output

A successful service reply is the last nonempty reply in its slot, even
when the script submits further requests to that slot. This follows from
the consumed bit in the reference transition. The projection reads no
sign, finish or credential entry.
-/
namespace TlsAuthentication.Foundations.Origins.SessionCut
open Targets Composition Experiment Spec.TlsConn Spec.TlsClient Spec.Tlsext Service

variable {Ω S A : Type} {g : Game Ω S A} {plan : ServicePlan S} {srv : Server S}
  {s : S} {h : History} {id i : Nat} {peer : ServerSend} {b : Wire}
  {packet reply : Bytes} {next : S}

@[expose] public def responses (id : Nat) (h : History) : List Bytes :=
  h.flatMap fun e => match e with
    | .output j bs => if j = id ∧ bs ≠ [] then [bs] else []
    | _ => []

private theorem response_append (id : Nat) (left right : History) :
    responses id (left ++ right) = responses id left ++ responses id right :=
  List.flatMap_append

private theorem spent_step
    (step : plan.Step srv s i packet next reply h)
    (spent : (plan.slot s id).consumed = true) :
    (plan.slot next id).consumed = true ∧ responses id (h ++ [.output i reply]) = [] := by
  unfold ServicePlan.Step at step
  split at step
  · rename_i active
    have other : id ≠ i := by
      rintro rfl
      rw [active.2] at spent
      contradiction
    obtain ⟨_,_,_,_,same,action⟩ := step
    refine ⟨(congrArg Slot.consumed (same id other)).trans spent,?_⟩
    rw [response_append,show responses id [.output i reply] = [] by simp [responses,Ne.symm other],
      List.append_nil]
    split at action
    · rw [action.2.1]; rfl
    · rw [action.2.1]; rfl
    · rw [action.2.2.1]; rfl
    obtain ⟨_,_,_,_,_,_,exchange⟩ := action
    split at exchange
    · rw [exchange.2]; rfl
    split at exchange
    · rw [exchange.2]; rfl
    obtain ⟨_,_,signed⟩ := exchange
    dsimp only at signed
    split at signed
    · rw [signed.2]; rfl
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,log⟩ := signed
    rw [log]
    rfl
  · obtain ⟨rfl,rfl,rfl⟩ := step
    exact ⟨spent,by simp [responses]⟩

public theorem spent_silent (honest : HonestServer g plan) (program : Script) (s : S)
    (log : List (Call × Result)) (spent : (plan.slot s id).consumed = true) :
    responses id (history g.server program s log) = [] := by
  induction program generalizing s log with
  | stop => rfl
  | client cmd next ih =>
    cases log with
    | nil => rfl
    | cons pair tail =>
      obtain ⟨call,r⟩ := pair
      rw [history]
      split
      · rfl
      split
      · rfl
      · exact ih r s tail spent
  | corrupt key next ih =>
    exact ih ((g.server.credential s key).getD []) s log spent
  | server i packet next ih =>
    obtain ⟨s',reply,entries,received⟩ :
        ∃ s' reply entries, g.server.receive s i packet = (s',reply,entries) :=
      ⟨_,_,_,rfl⟩
    obtain ⟨later,empty⟩ := spent_step (honest.transition _ _ _ _ _ _ received) spent
    rw [history,received]
    change responses id (entries ++ [.output i reply] ++ history g.server (next reply) s' log) = []
    rw [response_append,empty,ih reply s' log later]
    rfl

private theorem completed_step
    (step : plan.Step srv s i packet next reply h) (member : Entry.finish id peer ∈ h) :
    id = i ∧ (plan.slot next i).consumed = true ∧ reply ≠ [] ∧
      ∃ (head msgs raw : Bytes) (parts : List Bytes),
      reply = head ++ raw ∧ ClearRecords head msgs ∧ parts.length ≤ Channel.maxSeals ∧
      sealRecords peer.beforeFinished.serverHandshakeSecret 0 parts = some raw ∧
      peer.beforeFinished.helloTranscript ++ parts.flatten =
        peer.beforeFinished.transcript ++ Wire.bytes peer.finished := by
  unfold ServicePlan.Step at step
  split at step
  · obtain ⟨_,_,_,_,_,action⟩ := step
    split at action
    · rw [action.2.1] at member; contradiction
    · rw [action.2.1] at member; contradiction
    · rw [action.2.2.1] at member; contradiction
    obtain ⟨spent,_,_,_,_,_,exchange⟩ := action
    split at exchange
    · rw [exchange.2] at member; contradiction
    split at exchange
    · rw [exchange.2] at member; contradiction
    obtain ⟨_,neg,signed⟩ := exchange
    dsimp only at signed
    split at signed
    · rw [signed.2] at member; contradiction
    obtain ⟨_,_,_,ct,_,_,_,_,_,_,_,_,_,_,_,limit,sealedOk,output,log⟩ := signed
    rw [log] at member
    simp at member
    obtain ⟨rfl,rfl⟩ := member
    refine ⟨rfl,by rw [spent],?_,_,_,ct,_,output,Origins.clear_record _ neg.1,
      limit,sealedOk,?_⟩
    · rw [output]
      simp [clear,plain]
    · rw [Witness.Site.Direct.messages_join]
      exact frames _ _
  · rw [step.2.2] at member; contradiction

private theorem completed_script (honest : HonestServer g plan) (program : Script) (s : S)
    (log : List (Call × Result))
    (member : Entry.finish id peer ∈ history g.server program s log) :
    ∃ (prior : List Bytes) (head msgs raw : Bytes) (parts : List Bytes),
      responses id (history g.server program s log) = prior ++ [head ++ raw] ∧
      ClearRecords head msgs ∧ parts.length ≤ Channel.maxSeals ∧
      sealRecords peer.beforeFinished.serverHandshakeSecret 0 parts = some raw ∧
      peer.beforeFinished.helloTranscript ++ parts.flatten =
        peer.beforeFinished.transcript ++ Wire.bytes peer.finished := by
  induction program generalizing s log with
  | stop => rw [history] at member; contradiction
  | client cmd next ih =>
    cases log with
    | nil => rw [history] at member; contradiction
    | cons pair tail =>
      obtain ⟨call,r⟩ := pair
      rw [history] at member ⊢
      split at member
      · contradiction
      split at member
      · simp at member
      · rename_i same running
        rw [ite_eq_right same,ite_eq_right running]
        exact ih r s tail (by simpa using member)
  | corrupt key next ih =>
    rw [history] at member
    exact ih ((g.server.credential s key).getD []) s log (by simpa using member)
  | server i packet next ih =>
    obtain ⟨s',reply,entries,received⟩ :
        ∃ s' reply entries, g.server.receive s i packet = (s',reply,entries) :=
      ⟨_,_,_,rfl⟩
    rw [history,received] at member ⊢
    simp only [List.mem_append,List.mem_singleton,reduceCtorEq,false_or,or_false] at member
    rw [response_append]
    rcases member with here | later
    · obtain ⟨rfl,spent,nonempty,head,msgs,raw,parts,rfl,front,size,made,eq⟩ :=
        completed_step (honest.transition _ _ _ _ _ _ received) here
      refine ⟨responses id entries,head,msgs,raw,parts,?_,front,size,made,eq⟩
      rw [spent_silent honest _ _ _ spent,List.append_nil,response_append]
      simp [responses,nonempty]
    · obtain ⟨prior,head,msgs,raw,parts,tail,front,size,made,eq⟩ := ih reply s' log later
      rw [tail,← List.append_assoc]
      exact ⟨_,head,msgs,raw,parts,rfl,front,size,made,eq⟩

/-- Only nonempty public replies to this slot enter the selector. -/
@[expose] public def outgoing (id : Nat) (h : History) : Ledger :=
  let reply := (responses id h).getLast?.getD []
  scanPackets (reply.length / 5) 0 reply

public theorem issued_outgoing (honest : HonestServer g plan) (a : A) (ω : Ω) (v : Observation)
    (issued : Issued (g.log a ω v) id peer b) :
    let k := peer.beforeFinished.serverHandshakeSecret
    let tx := outgoing id (g.log a ω v)
    ∃ parts : List Bytes, parts.flatten = b.encryptedFlight ∧ tx.length = parts.length ∧
      parts.length ≤ Channel.maxSeals ∧ Opens k 0 tx b.encryptedFlight ∧
      SealedPackets k 0 parts tx := by
  obtain ⟨prior,head,msgs,raw,parts,read,front,limit,sealedOk,eq⟩ :=
    completed_script honest (g.script a ω) (g.initial ω) v.log (finish_mem issued)
  rw [issued.2.2.2.1,issued.2.2.2.2.1,issued.2.2.1,
    ← Origins.transcript,← frames] at eq
  have same := List.append_cancel_left eq
  obtain ⟨sent,frame,service,seals,len⟩ := sealed_packets (issued_suite honest a ω v issued) sealedOk
  have parse : outgoing id (g.log a ω v) = sent := by
    change responses id (g.log a ω v) = _ at read
    unfold outgoing
    rw [read]
    simp only [List.getLast?_concat, Option.getD_some]
    exact scan_flight front frame service (Nat.le_refl _)
  rw [same] at service
  dsimp only
  rw [parse]
  exact ⟨parts,same,len,limit,service,seals⟩

end TlsAuthentication.Foundations.Origins.SessionCut
