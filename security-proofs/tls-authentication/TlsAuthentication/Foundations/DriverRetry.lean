module

public import TlsAuthentication.Foundations.DriverOffer
import all TlsAuthentication.Execution
import all TlsAuthentication.Targets.Client
import all TlsAuthentication.Foundations.HelloAgree
import all tls.Connection.State
import all tls.ClientComp
import all tls.Messages.KeyExchange
import all tls.Wire
import all Spec

/-! # Computing the effective ClientHello, including retry

Locate the initial draw sequence at the first incoming message. In the
retry case locate the combined sequence at the second message and drop
the first builder's requests. This also covers two messages delivered
during a single library call.
-/

namespace TlsAuthentication.Targets.Recorder.Progress
open Spec.TlsConn Spec.Tlsext Composition Experiment Foundations

variable {addr : Vector UInt8 4} {host : Spec.Host} {s last : State} {r : Recorder}
  {log : List (Call × Result)} {t pre post : Trace} {m : Incoming} {cfg : Config}
  {offer : Hello} {b : Wire} {tail : Trace}


@[expose] public def secondOffer (addr : Vector UInt8 4) (host : Spec.Host) (s : State)
    (log : List (Call × Result)) (cfg : Config) (first : Hello) (retry : ServerHello) :=
  let both := requests cfg ++ retryRequests cfg first retry
  let answers := loggedAnswers addr host 0 s log 1 both
  fill (answers.drop (requests cfg).length) (buildClientHello2 cfg first retry)

public theorem second_offer {out out' : Bytes} {first : Hello} {retry : ServerHello}
    {hrr : Incoming} {rest : Trace}
    (logged : Logged r addr host 0 s log last t)
    (limit : firstHelloSize cfg ≤ Spec.Tlsrecord.maxPlaintextLength)
    (one : Runs (buildClientHello cfg) t (first,out)
      (sent out :: .incoming hrr :: .action .sendChangeCipherSpec () :: rest))
    (two : Runs (buildClientHello2 cfg first retry) rest (offer,out')
      (sent out' :: .incoming m :: post)) :
    secondOffer addr host s log cfg first retry = some (offer,out') := by
  obtain ⟨xs,cut,demand⟩ := first_requests one
  obtain ⟨ys,cut',demand'⟩ := second_requests two
  have split : t = beforeSecond xs out hrr ys out' ++ .incoming m :: post := by
    rw [cut,cut']
    simp [beforeSecond,sent]
  have small : Small ((replies (beforeSecond xs out hrr ys out')).map Prod.fst) := by
    rw [replies_second,List.map_append,demand,demand']
    exact small_both limit _ _
  have got := logged_answers logged split small
  rw [mark_second,replies_second,List.map_append,demand,demand'] at got
  have len := congrArg List.length demand
  rw [List.length_map] at len
  dsimp only [secondOffer]
  rw [got,← len,List.drop_left]
  exact fill_ok (cut' ▸ two)

@[expose] public def effective (addr : Vector UInt8 4) (host : Spec.Host) (s : State)
    (log : List (Call × Result)) (cfg : Config) (hrr : Option Handshake) : Option Hello := do
  let (first,_) ← initialOffer addr host s log cfg
  match hrr with
  | none => return first
  | some msg =>
    let .ok (some retry) := readHelloRetryRequest first ⟨msg,true⟩ | none
    let (second,_) ← secondOffer addr host s log cfg first retry
    return second

public theorem effective_offer (logged : Logged r addr host 0 s log last t)
    (limit : firstHelloSize cfg ≤ Spec.Tlsrecord.maxPlaintextLength)
    (built : b.Hellos cfg t offer tail) :
    effective addr host s log cfg (b.retry.map fun pair => pair.1.toHandshake) = some offer := by
  obtain ⟨first,after,one,next⟩ := built
  cases mode : b.retry with
  | none =>
    rw [mode] at next
    obtain ⟨rfl,_,rfl⟩ := next
    rw [effective,initial_offer logged limit one]
    rfl
  | some pair =>
    obtain ⟨msg,ch⟩ := pair
    rw [mode] at next
    obtain ⟨retry,rest,rfl,parse,two⟩ := next
    have start := initial_offer logged limit one
    have second := second_offer logged limit one two
    simp only [effective,start,Option.map_some,Option.bind_eq_bind,Option.bind_some,
      retry_boundary_free,parse,second]
    rfl

end TlsAuthentication.Targets.Recorder.Progress
