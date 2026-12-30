module

public import TlsAuthentication.Foundations.GenExecHello
import all TlsAuthentication.Foundations.OfferNegotiation
import all TlsAuthentication.Foundations.OfferRead
import all TlsAuthentication.Foundations.HelloDemand
import all TlsAuthentication.Targets.Client
import all TlsAuthentication.Handshake
import all tls.Messages.ClientHello
import all tls.Messages.Session
import all tls.ClientComp
import all tls.Wire

/-!
# Replaying the negotiated session including a fresh retry

Rebase both ClientHello builders on the same draw replies. Preserve the
intervening send, retry and compatibility steps. The reconstructed trace
stops before certificate checks and needs no later draws.
-/

namespace TlsAuthentication.Foundations.Generator.Machine
open Targets Composition Experiment Spec.TlsConn Spec.TlsClient Recorder.Progress

variable {cfg : Config} {t tail : Trace} {b : Wire} {s : Session}
  {xs ys : List Reply}

private theorem rebase_hellos {h : Hello} (built : b.Hellos cfg t h tail)
    (after : Trace) (quiet : events after = []) :
    ∃ trace zs, b.Hellos cfg trace h after ∧
      replies t = zs ++ replies tail ∧ events trace = zs.map event := by
  obtain ⟨first,more,start,again⟩ := built
  obtain ⟨left,cut,_⟩ := first_requests start
  have firstRun := shift_tail start _ cut
  cases choice : b.retry with
  | none =>
    rw [choice] at again
    obtain ⟨rfl,read,effective⟩ := again
    refine ⟨_,left,⟨first,.incoming b.serverHello :: after,
      firstRun (.action (.send [Wire.bytes b.clientHello]) () :: .incoming b.serverHello :: after),
      ?_⟩,?_,?_⟩
    · rw [choice]; exact ⟨rfl,read,effective⟩
    · rw [cut,replies_append,replies_event]
      rfl
    · rw [events_append,only_draws]
      change _ ++ events after = _
      rw [quiet,List.append_nil]
  | some pair =>
    obtain ⟨hrr,second⟩ := pair
    rw [choice] at again
    obtain ⟨retry,rest,rfl,read,rerun⟩ := again
    obtain ⟨right,cut',_⟩ := second_requests rerun
    let finish : Trace := .action (.send [Wire.bytes second]) () :: .incoming b.serverHello :: after
    let middle : Trace := right.map event ++ finish
    let more' : Trace := .incoming hrr :: .action .sendChangeCipherSpec () :: middle
    refine ⟨_,left ++ right,⟨first,more',
      firstRun (.action (.send [Wire.bytes b.clientHello]) () :: more'),?_⟩,?_,?_⟩
    · rw [choice]
      exact ⟨retry,middle,rfl,read,shift_tail rerun _ cut' finish⟩
    · rw [cut,replies_append,replies_event,List.append_assoc]
      change left ++ replies rest = _
      rw [cut',replies_append,replies_event]
      rfl
    · rw [events_append,only_draws,List.map_append]
      change _ ++ events (right.map event ++ finish) = _
      rw [events_append,only_draws]
      change _ ++ (_ ++ events after) = _
      rw [quiet,List.append_nil]

public theorem negotiated_full (neg : b.Negotiated cfg t s tail)
    (fresh : NewShare cfg b t) (pref : xs ++ ys <+: replies t)
    (demand : xs.map Prod.fst = requests cfg)
    (extra : ys.map Prod.fst = retrySchedule cfg) :
    ∃ trace, b.Negotiated cfg trace s [] ∧ events trace = (xs ++ ys).map event := by
  obtain ⟨hello,initial,hellos,accepted,ee,req⟩ := neg
  let after : Trace := [.action (.setReadKeys initial.serverHandshakeSecret) (),
    .incoming b.extensions] ++ b.request.toList.map Step.incoming ++ []
  have quiet : events after = [] := by unfold after; cases b.request <;> rfl
  obtain ⟨trace,zs,built,cut,draws⟩ := rebase_hellos hellos after quiet
  obtain ⟨rs,split,_,shape⟩ := hello_replies hellos
  have same : zs = rs := List.append_cancel_right (cut.symm.trans split)
  have layout : (xs ++ ys).map Prod.fst = zs.map Prod.fst := by
    rw [List.map_append,demand,extra,same,shape fresh]
  have len := congrArg List.length layout
  simp only [List.length_map] at len
  obtain ⟨_,prefixEq⟩ := pref
  have actual := congrArg (List.take (xs ++ ys).length) (prefixEq.trans cut)
  rw [List.take_left,List.take_left' len.symm] at actual
  rw [actual]
  exact ⟨trace,⟨hello,initial,built,shift_tail accepted [] rfl after,ee,req⟩,draws⟩

end TlsAuthentication.Foundations.Generator.Machine
