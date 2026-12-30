module

public import TlsAuthentication.Foundations.SessionAttemptsRead
import all TlsAuthentication.Foundations.AnnotateConnect
import all TlsAuthentication.Foundations.CaptureRun
import all TlsAuthentication.Api
import TlsAuthentication.Connect
import all tls.Records.Input
import all tls.Records.Keys
import all tls.Connection.State
import all tls.Connection.Driver
import all tls.Connection
import all tls.Wire.Presentation
import all tls.Wire
import all HostComp
import all Partial
import all Spec
import all Init.Data.Range.Basic
import Init.Data.Range.Lemmas

/-!
# A failed protected read rules out later acceptance in this connection

This argument uses the actual API host counters. The schedule after a
failed connect can include any number of BIO operations and retries.
-/

namespace TlsAuthentication.Foundations.Origins.SessionCut
open Targets Composition Experiment Spec.TlsConn Spec.Tlsext Spec.Tlsrecord
open Targets.Recorder Bridge

variable {ans : Spec.Answers} {env : Env} {m n : Count} {s t atRead : State}
  {k : TrafficKeys} {h : Header} {body rest : Bytes} {addr : Vector UInt8 4} {reply : Result}

private theorem pending_live
    (h : Recorder.StepAt ans n (Spec.TlsConn.execute .connect) env s reply t m)
    (pending : s.handshakeDone = false) (live : t.stage ≠ .failed) (alive : s.stage ≠ .failed) :
    At ans n continueHandshake env {s with status := {}} () t m := by
  unfold Spec.TlsConn.execute runCall at h
  obtain ⟨first,mid,i,read,h⟩ := Recorder.op_at_bind h
  cases read
  obtain ⟨_,started,j,set,h⟩ := Recorder.op_at_bind h
  cases set
  split at h
  · rename_i failed
    cases stage : s.stage <;> simp [stage] at failed
    exact (alive stage).elim
  obtain ⟨_,_,_,body,h⟩ := Recorder.op_at_bind h
  cases h
  unfold connect at body
  have body := Recorder.call_at_get body
  dsimp only at body
  split at body
  · rename_i done
    change s.handshakeDone = true at done
    rw [pending] at done
    contradiction
  rcases Recorder.call_at_cases body with stop | ⟨_,_,_,clear,running⟩
  · cases stop
  cases clear
  rcases Recorder.call_at_cases running with stop | ⟨_,_,_,completed,rest⟩
  · exact Recorder.complete_live stop live
  cases rest
  exact Recorder.complete_live completed live

public theorem connect_authenticates
    (run : (Spec.TlsConn.step addr s .connect).run.run ans = .done (t,reply))
    (alive : s.stage ≠ .failed) (pending : s.handshakeDone = false) (live : t.stage ≠ .failed)
    (path : ReadsAt ans ⟨addr,ans .clock 0 / 10^9⟩ atRead beginCounts
      {s with status := {}} continueHandshake)
    (keyed : atRead.records.readKeys = some k) (app : h.type = ContentType.application_data)
    (input : atRead.transport.input = Codec.encode h ++ body ++ rest)
    (len : h.length.toNat = body.length) :
    Channel.authenticated k.secret.suite k.key k.iv k.seq.toNat (Codec.encode h ++ body) := by
  let m := ((Spec.TlsConn.step addr s .connect).run.runFrom ans (fun _ => 0)).2
  have full : (Spec.TlsConn.step addr s .connect).run.runFrom ans (fun _ => 0) =
      (.done (t,reply),m) := Prod.ext run rfl
  unfold Spec.TlsConn.step at full
  obtain ⟨time,idx,clock,h⟩ := split_at full
  cases clock
  obtain ⟨⟨result,last⟩,j,body,h⟩ := split_at h
  cases h
  have cont : At ans beginCounts continueHandshake ⟨addr,ans .clock 0 /10^9⟩
      {s with status := {}} () t m := pending_live body pending live alive
  obtain ⟨_,_,ok⟩ := path.successful cont
  exact read_authenticated keyed app input len ok

public theorem no_reconnect {host : Spec.Host} {i : Nat} {pairs : List (Call × Result)}
    {last : State} (failed : t.stage = .failed)
    (steps : Plays (spec addr) host i t (pairs.map Prod.fst) (pairs.map Prod.snd) last)
    (commands : ∀ q ∈ pairs.map Prod.fst, ∃ c : Command, q = c.call) :
    (.connect, .ret 1) ∉ pairs := by
  induction pairs generalizing t i with
  | nil => simp
  | cons qr pairs ih =>
    obtain ⟨q,r⟩ := qr
    obtain ⟨cmd,eq⟩ := commands q List.mem_cons_self
    obtain ⟨mid,hop,tail⟩ := Recorder.plays_cons steps
    have stuck : mid.stage = .failed := Classical.byContradiction fun live =>
      (Recorder.previous_alive cmd (by rw [← eq]; exact hop) live) failed
    intro accepted
    rcases List.mem_cons.mp accepted with head | later
    · cases head
      have freeze : stepAt (spec addr) host i t .connect =
          .done ({t with status.error := true}, .ret (-1)) := by
        cases t
        cases failed
        rfl
      rw [freeze] at hop
      cases hop
    · exact ih stuck tail (fun q h => commands q (List.mem_cons_of_mem _ h)) later

public theorem ReadsAt.first {receiver : Receiver}
    (waiting : s.stage = .handshake receiver) (outside : s.inMessage = false)
    (openPeer : s.receivedClose = false) :
    ReadsAt ans env s n s continueHandshake := by
  unfold continueHandshake
  refine ReadsAt.right (x:=s) (t:=s) (m:=n) rfl ?_
  simp only [outside,Bool.false_eq_true,↓reduceIte]
  unfold receiveHandshake
  refine ReadsAt.right (x:=s) (t:=s) (m:=n) rfl ?_
  simp only [waiting,Bool.false_eq_true,↓reduceIte]
  refine ReadsAt.right (x:=s) (t:=s) (m:=n) rfl ?_
  simp only [waiting,↓reduceIte]
  refine ReadsAt.right (x:=s) (t:=s) (m:=n) rfl ?_
  simp only [openPeer,Bool.false_eq_true,↓reduceIte]
  apply ReadsAt.left
  unfold receiveRecords
  refine ReadsAt.right (x:=s) (t:=s) (m:=n) rfl ?_
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  apply ReadsAt.left
  have size : ([:s.transport.input.length + 1] : Std.Legacy.Range).size =
      s.transport.input.length + 1 := by simp [Std.Legacy.Range.size]
  rw [size,List.range'_succ,List.forIn_cons]
  apply ReadsAt.left
  refine ReadsAt.right (x:=s) (t:=s) (m:=n) rfl ?_
  simp only [openPeer,Reading.continues,waiting,Bool.not_true,Bool.false_or,
    Bool.false_eq_true,↓reduceIte]
  exact .left .here

variable {host : Spec.Host} {i : Nat} {pairs : List (Call × Result)} {last : State}

/-- Rejection ends all opportunities on the same connection, including
the current call. The script after the attempted read is arbitrary. -/
public theorem rejection_stops
    (step : stepAt (spec addr) host i s .connect = .done (t,reply))
    (steps : Plays (spec addr) host (i+1) t (pairs.map Prod.fst) (pairs.map Prod.snd) last)
    (commands : ∀ q ∈ pairs.map Prod.fst, ∃ c : Command, q = c.call)
    (alive : s.stage ≠ .failed) (pending : s.handshakeDone = false)
    (path : ReadsAt (host (i+1)) ⟨addr,host (i+1) .clock 0 / 10^9⟩ atRead beginCounts
      {s with status := {}} continueHandshake)
    (keyed : atRead.records.readKeys = some k) (app : h.type = ContentType.application_data)
    (input : atRead.transport.input = Codec.encode h ++ body ++ rest)
    (len : h.length.toNat = body.length)
    (reject : ¬ Channel.authenticated k.secret.suite k.key k.iv k.seq.toNat
      (Codec.encode h ++ body)) :
    t.stage = .failed ∧ (.connect, .ret 1) ∉ (.connect, reply) :: pairs := by
  have run : (Spec.TlsConn.step addr s .connect).run.run (host (i+1)) =
      .done (t,reply) := step
  have failed : t.stage = .failed := Classical.byContradiction fun live =>
    reject (connect_authenticates run alive pending live path keyed app input len)
  refine ⟨failed,fun accepted => ?_⟩
  rcases List.mem_cons.mp accepted with head | later
  · cases head
    have done := (connect_success run).2
    rw [failed] at done
    contradiction
  · exact no_reconnect failed steps commands later

/-- In particular the first complete protected packet of a suspended
handshake is fatal on rejection. The path is derived by unfolding the
driver's actual record loop. -/
public theorem rejection_first {receiver : Receiver}
    (step : stepAt (spec addr) host i s .connect = .done (t,reply))
    (steps : Plays (spec addr) host (i+1) t (pairs.map Prod.fst) (pairs.map Prod.snd) last)
    (commands : ∀ q ∈ pairs.map Prod.fst, ∃ c : Command, q = c.call)
    (waiting : s.stage = .handshake receiver) (outside : s.inMessage = false)
    (openPeer : s.receivedClose = false)
    (keyed : s.records.readKeys = some k) (app : h.type = ContentType.application_data)
    (input : s.transport.input = Codec.encode h ++ body ++ rest)
    (len : h.length.toNat = body.length)
    (reject : ¬ Channel.authenticated k.secret.suite k.key k.iv k.seq.toNat
      (Codec.encode h ++ body)) :
    t.stage = .failed ∧ (.connect, .ret 1) ∉ (.connect, reply) :: pairs := by
  exact rejection_stops step steps commands (by simp [waiting])
    (by simp [State.handshakeDone,waiting])
    (ReadsAt.first (s := {s with status := {}}) waiting outside openPeer)
    keyed app input len reject

end TlsAuthentication.Foundations.Origins.SessionCut
