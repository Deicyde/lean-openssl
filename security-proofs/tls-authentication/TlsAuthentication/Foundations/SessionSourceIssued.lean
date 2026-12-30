module

public import TlsAuthentication.Foundations.SessionSourceInput
import all TlsAuthentication.Foundations.SessionAttemptsOutput
import all TlsAuthentication.Foundations.SessionCutService
import all TlsAuthentication.Foundations.OriginsWire
import all TlsAuthentication.Foundations.OriginsEmit
import all TlsAuthentication.Foundations.Channel
import all TlsAuthentication.Witness.ClientRecords
import all TlsAuthentication.Targets.Game
import all tls.Messages.Session
import all tls.Records.Output
import all tls.Wire

/-!
# Recovering every signed service flight from its input prefix

All service state in the final reconstruction is the initial state.
The same computation works on the entire projected history, any suffix
after the issuing input, or the prefix ending at that input.
-/

namespace TlsAuthentication.Foundations.Origins.SessionCut.Batch
open Targets Composition Experiment Spec.TlsConn Spec.TlsClient Spec.Tlsext Spec.Tls13
open Service Channel

variable {Ω S A : Type} {g : Game Ω S A} {plan : ServicePlan S} {srv : Server S}
  {st : S} {h : History} {id : Nat} {peer : ServerSend} {b : Wire}

attribute [local irreducible] Service.sealRecords Channel.serverExchange
  Source.finished

private theorem source_history (honest : HonestServer g plan) (program : Script)
    (st : S) (log : List (Call × Result))
    (member : Targets.Entry.finish id peer ∈ history g.server program st log) :
    let h := history g.server program st log
    let s := peer.beforeFinished.suite
    let k := peer.beforeFinished.serverHandshakeSecret
    id < plan.slots ∧ (plan.slot st id).consumed = false ∧
    ∃ src raw prior, inspect g.server plan st id (inputs id h) = some (s,src) ∧
      peer.beforeFinished.helloTranscript = src.hellos s ∧
      peer.beforeFinished.transcript = src.transcript s ∧
      Wire.bytes peer.finished = src.finished s (macKey k) ∧
      (src.fragments s (macKey k)).length ≤ maxSeals ∧
      ClearRecords (clear src.hello.toHandshake) (Wire.bytes src.hello.toHandshake) ∧
      responses id h = prior ++ [clear src.hello.toHandshake ++ raw] ∧
      sealRecords k 0 (src.parts s (macKey k)) = some raw := by
  induction program generalizing st log with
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
        exact ih r st tail (by simpa using member)
  | corrupt key next ih =>
    rw [history] at member
    exact ih ((g.server.credential st key).getD []) st log (by simpa using member)
  | server i packet next ih =>
    obtain ⟨st',reply,entries,received⟩ :
        ∃ st' reply entries, g.server.receive st i packet = (st',reply,entries) :=
      ⟨_,_,_,rfl⟩
    rw [history,received] at member ⊢
    simp only [List.mem_append,List.mem_singleton,reduceCtorEq,false_or,or_false] at member
    have step := honest.transition _ _ _ _ _ _ received
    dsimp only
    rcases member with here | later
    · obtain ⟨rfl,allowed,active,spent,src,raw,build,hello,transcript,last,size,clearOK,eq,made⟩ :=
        step_source step here
      refine ⟨allowed,active,src,raw,responses id entries,?_,hello,transcript,last,size,clearOK,?_,made⟩
      · rw [inputs_append,inputs_append,inputs_append,
          show inputs id [.input id packet] = [packet] by simp [inputs]]
        simp only [List.cons_append]
        exact inspect_first build _
      · rw [response_append,spent_silent honest _ _ _ spent,List.append_nil,response_append]
        have nonempty : reply ≠ [] := by rw [eq]; simp [clear,plain]
        rw [show responses id [.output id reply] = [reply] by simp [responses,nonempty],eq]
        rfl
    · obtain ⟨allowed,active,src,raw,prior,build,hello,transcript,last,size,clearOK,eq,made⟩ :=
        ih reply st' log later
      obtain ⟨prev,same⟩ := inspect_later step allowed active (history g.server (next reply) st' log)
      rw [response_append,eq,← List.append_assoc]
      exact ⟨allowed,prev,src,raw,_,same.trans build,hello,transcript,last,size,clearOK,rfl,made⟩

public theorem issued_source (honest : HonestServer g plan) (a : A) (ω : Ω) (v : Observation)
    (issued : Issued (g.log a ω v) id peer b) :
    let s := peer.beforeFinished.suite
    let k := peer.beforeFinished.serverHandshakeSecret
    let tx := outgoing id (g.log a ω v)
    ∃ src, inspect g.server plan (g.initial ω) id (inputs id (g.log a ω v)) = some (s,src) ∧
      peer.beforeFinished.helloTranscript = src.hellos s ∧
      peer.beforeFinished.transcript = src.transcript s ∧
      Wire.bytes peer.finished = src.finished s (macKey k) ∧
      (∀ fk, src.parts s fk = src.fragments s fk) ∧
      (src.parts s (macKey k)).flatten = b.encryptedFlight ∧
      SealedPackets k 0 (src.parts s (macKey k)) tx := by
  obtain ⟨_,_,src,raw,prior,build,hello,msg,last,size,front,read,sealedOk⟩ :=
    source_history honest (g.script a ω) (g.initial ω) v.log (finish_mem issued)
  obtain ⟨sent,frame,service,seals,len⟩ := sealed_packets (issued_suite honest a ω v issued) sealedOk
  have parse : outgoing id (g.log a ω v) = sent := by
    change responses id (g.log a ω v) = _ at read
    unfold outgoing
    rw [read]
    simp only [List.getLast?_concat,Option.getD_some]
    exact scan_flight front frame service (Nat.le_refl _)
  dsimp only
  rw [parse]
  refine ⟨src,build,hello,msg,last,fun _ => Source.no_clipping size,?_,seals⟩
  apply List.append_cancel_left (as := peer.beforeFinished.helloTranscript)
  rw [Source.no_clipping size,Source.fragments,Witness.Site.Direct.rejoin,List.flatten_append,
    List.flatten_singleton,← last,← List.append_assoc,hello,← Source.transcript,← msg,← hello]
  rw [issued.2.2.2.1,issued.2.2.2.2.1,issued.2.2.1,← Origins.transcript,← frames]

end TlsAuthentication.Foundations.Origins.SessionCut.Batch
