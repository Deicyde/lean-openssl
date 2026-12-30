module

public import TlsAuthentication.Foundations.GenExecRetry
public import TlsAuthentication.Foundations.DrawSourceHello
import all TlsAuthentication.Foundations.HelloDemand
import all TlsAuthentication.Targets.Client
import all TlsAuthentication.Handshake
import all tls.ClientComp
import all tls.Messages.ClientHello
import all tls.Messages.KeyExchange
import all tls.Messages.HelloChecks
import all tls.Wire

/-!
# The actual generator replies for one or two ClientHellos

Cut the observed trace at the end of the effective ClientHello. Each
draw retains its recorded bytes. A retry that reuses the original keys
adds no draws, and a retry for a new share uses the configured schedule.
-/

namespace TlsAuthentication.Foundations.Generator.Machine
open Targets Composition Experiment Spec.TlsConn Spec.TlsClient Recorder.Progress
open Spec.Tlsext

variable {cfg : Config} {t tail : Trace} {b : Wire} {h : Hello}
  {r : Recorder} {addr : Vector UInt8 4} {x : Sample} {view : Observation}
  {last : Spec.TlsConn.State} {w : Flight}

private theorem actual_retry {first : Hello} {hrr : Incoming} {second : Handshake}
    {retry : ServerHello} {after : Trace}
    (chosen : b.retry = some (hrr,second))
    (built : Runs (buildClientHello cfg) t (first,Wire.bytes b.clientHello) after)
    (read : readHelloRetryRequest first hrr = .ok (some retry))
    (fresh : NewShare cfg b t) : retryRequests cfg first retry ≠ [] := by
  obtain ⟨_,_,other,_,again,found,start,pick,extra⟩ := fresh
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj (Option.some.inj (chosen.symm.trans found))
  have same := Option.some.inj ((Recorder.readFirst_eq built).symm.trans
    (Recorder.readFirst_eq start))
  have eq : first = other := congrArg Prod.fst same
  subst other
  cases read.symm.trans pick
  exact extra

public theorem hello_schedule (built : b.Hellos cfg t h tail) :
    ∃ xs : List Reply, replies t = xs ++ replies tail ∧
      ((xs.map Prod.fst = requests cfg ∧ ¬ NewShare cfg b t) ∨
        (xs.map Prod.fst = requests cfg ++ retrySchedule cfg ∧ NewShare cfg b t)) := by
  obtain ⟨first,more,start,again⟩ := built
  obtain ⟨xs,cut,demand⟩ := first_requests start
  cases choice : b.retry with
  | none =>
    rw [choice] at again
    obtain ⟨rfl,_,_⟩ := again
    refine ⟨xs,?_,.inl ⟨demand,?_⟩⟩
    · rw [cut,replies_append,replies_event]
      rfl
    rintro ⟨_,_,_,_,_,found,_⟩
    rw [choice] at found
    contradiction
  | some pair =>
    obtain ⟨hrr,second⟩ := pair
    rw [choice] at again
    obtain ⟨retry,rest,rfl,read,rerun⟩ := again
    obtain ⟨ys,cut',demand'⟩ := second_requests rerun
    refine ⟨xs ++ ys,?_,?_⟩
    · rw [cut,replies_append,replies_event,List.append_assoc]
      change xs ++ replies rest = _
      rw [cut',replies_append,replies_event]
      rfl
    rw [List.map_append,demand,demand']
    by_cases extra : retryRequests cfg first retry = []
    · exact .inl ⟨by rw [extra,List.append_nil],
        fun fresh => actual_retry choice start read fresh extra⟩
    exact .inr ⟨by rw [retry_schedule start read extra],
      ⟨_,_,_,_,_,choice,start,read,extra⟩⟩

public theorem hello_replies (built : b.Hellos cfg t h tail) :
    ∃ xs : List Reply, replies t = xs ++ replies tail ∧
      (xs.map Prod.fst = requests cfg ∨ xs.map Prod.fst = requests cfg ++ retrySchedule cfg) ∧
      (NewShare cfg b t → xs.map Prod.fst = requests cfg ++ retrySchedule cfg) := by
  obtain ⟨xs,cut,⟨plain,no⟩ | ⟨extra,_⟩⟩ := hello_schedule built
  · exact ⟨xs,cut,.inl plain,fun fresh => (no fresh).elim⟩
  exact ⟨xs,cut,.inr extra,fun _ => extra⟩

public theorem captured_hello_replies (cap : Captured r addr x view last t b w) :
    ∃ xs : List Reply, xs <+: replies t ∧
      (xs.map Prod.fst = requests x.config ∨
        xs.map Prod.fst = requests x.config ++ retrySchedule x.config) ∧
      (NewShare x.config b t → xs.map Prod.fst = requests x.config ++ retrySchedule x.config) := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,⟨_,neg⟩,_⟩ := cap.2.2.2.2.2.2.1
  obtain ⟨_,_,offered,_⟩ := neg
  obtain ⟨xs,cut,shape⟩ := hello_replies offered
  exact ⟨xs,⟨_,cut.symm⟩,shape⟩

end TlsAuthentication.Foundations.Generator.Machine
