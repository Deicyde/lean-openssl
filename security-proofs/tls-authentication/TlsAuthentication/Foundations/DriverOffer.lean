module

public import TlsAuthentication.Foundations.DriverDrawAnswers
public import TlsAuthentication.Foundations.DriverClear
public import TlsAuthentication.Foundations.HelloAgree
import all TlsAuthentication.Execution
import all TlsAuthentication.Targets.Client
import all TlsAuthentication.Foundations.HelloAgree
import all TlsAuthentication.Foundations.HelloSecret
import all tls.Connection.State
import all tls.ClientComp
import all tls.Messages.KeyExchange
import all tls.Wire
import all Spec

/-! # Replaying the ClientHello builder from the logged API calls

Only the public configuration, finite host function, setup state and
list of actual API calls are needed for the first offer. The incoming
message fixes the boundary in the proof, never in the decoder.
-/

namespace TlsAuthentication.Targets.Recorder.Progress
open Spec.TlsConn Spec.Tlsext Composition Experiment Foundations

variable {α : Type}

@[expose] public def fill : List Reply → ClientComp α → Option α
  | [], .pure a => some a
  | (_,bs) :: xs, .action (.draw _ _) k => fill xs (k bs)
  | _, _ => none

public theorem fill_ok {xs : List Reply} {p : ClientComp α} {a : α} {tail : Trace}
    (run : Runs p (xs.map event ++ tail) a tail) : fill xs p = some a := by
  induction xs generalizing p with
  | nil =>
    have eq := Targets.silent_value run rfl
    rw [eq,fill]
  | cons x xs ih =>
    rw [List.map_cons,List.cons_append,event] at run
    generalize h : tail = rest at run
    have real : Runs p (.action (.draw x.1.1 x.1.2) x.2 :: (xs.map event ++ tail)) a rest := by
      rw [h]
      exact run
    cases real with
    | done =>
      have impossible := congrArg List.length h
      simp only [List.length_cons,List.length_append] at impossible
      omega
    | act _ next =>
      subst rest
      rw [fill]
      exact ih next

variable {addr : Vector UInt8 4} {host : Spec.Host} {s last : State} {r : Recorder}
  {log : List (Call × Result)} {t pre post : Trace} {m : Incoming} {cfg : Config}
  {offer : Hello} {b : Wire} {tail : Trace}

@[expose] public def initialOffer (addr : Vector UInt8 4) (host : Spec.Host) (s : State)
    (log : List (Call × Result)) (cfg : Config) :=
  fill (loggedAnswers addr host 0 s log 0 (requests cfg)) (buildClientHello cfg)

public theorem initial_offer {out : Bytes}
    (logged : Logged r addr host 0 s log last t)
    (limit : firstHelloSize cfg ≤ Spec.Tlsrecord.maxPlaintextLength)
    (run : Runs (buildClientHello cfg) t (offer,out) (sent out :: .incoming m :: post)) :
    initialOffer addr host s log cfg = some (offer,out) := by
  obtain ⟨xs,cut,demand⟩ := first_requests run
  have split : t = (xs.map event ++ [sent out]) ++ .incoming m :: post := by simpa using cut
  have small : Small ((replies (xs.map event ++ [sent out])).map Prod.fst) := by
    rw [replies_append,replies_event]
    change Small ((xs ++ []).map Prod.fst)
    rw [List.append_nil,demand]
    exact small_requests limit
  have got := logged_answers logged split small
  rw [mark_append,mark_event,replies_append,replies_event] at got
  change loggedAnswers addr host 0 s log 0 ((xs ++ []).map Prod.fst) = xs ++ [] at got
  rw [List.append_nil,demand] at got
  rw [initialOffer,got]
  exact fill_ok (cut ▸ run)

end TlsAuthentication.Targets.Recorder.Progress
