module

public import TlsAuthentication.Foundations.GenExecRun
public import TlsAuthentication.Foundations.GenExecInput
import all TlsAuthentication.Foundations.OfferPrice
import all TlsAuthentication.Foundations.DrawReplay
import all TlsAuthentication.Foundations.DrawDemand
import all TlsAuthentication.Targets.Client
import all tls.Messages.ClientHello
import all tls.ClientComp

/-! # Rebuilding the actual initial ClientHello in the generator game

The reader obtains the configuration from the input bits, computes the
requests and feeds the replies to the reference program. It needs no
experiment sample or log.
-/

namespace TlsAuthentication.Foundations.Generator.Machine
open Targets Composition Experiment Circuit Spec.TlsConn Spec.TlsClient Recorder.Progress
open Origins.ShareCases (replay)

variable {Ω S : Type} {d : Deployment Ω S} {plan : ServicePlan S} {en : Enrollment Ω}
  {q : Resources} {u v : Ω} {xs : List Reply} {n : Nat} {bs : Bytes} {a : d.Attacker}

@[expose] public def unpack (bits : Bits) :
    Option (PublicInput × (Key → Option Bytes) × Bytes × List Reply) := do
  let (p,cred,s,tail) ← readAux bits
  let (replies,_) ← readReplies (requests p.cfg) tail
  return (p,cred,s,replies)

@[expose] public def rebuild (bits : Bits) : Option (Hello × Bytes) := do
  let (p,_,_,replies) ← unpack bits
  runDraws replies (buildClientHello p.cfg)

public theorem unpack_sent (env : Conditional.Environment d plan en q)
    (hu : d.law.support u) (demand : xs.map Prod.fst = requests (d.publicInput u).cfg) :
    unpack (Generator.sent d plan en u xs) =
      some (d.publicInput u,d.server.credential (d.initial u),serviceTape d plan u,xs) := by
  have got := read_real xs []
  rw [List.append_nil,demand] at got
  rw [Generator.sent,unpack,read_aux env hu]
  simp only [Bind.bind,Option.bind,got,Pure.pure]

public theorem rebuild_sent {view : Observation} {last : Spec.TlsConn.State}
    {t : Trace} {b : Wire} {w : Flight}
    (env : Conditional.Environment d plan en q) (hu : d.law.support u)
    (cap : Captured (Recorder.instrument Recorder.actual) d.address
      (d.game.sample a u) view last t b w)
    (pref : xs.map event <+: t) (demand : xs.map Prod.fst = requests (d.publicInput u).cfg) :
    ∃ hello, rebuild (Generator.sent d plan en u xs) = some (hello,Wire.bytes b.clientHello) ∧
      ∀ tail, Runs (buildClientHello (d.publicInput u).cfg) (xs.map event ++ tail)
        (hello,Wire.bytes b.clientHello) tail := by
  obtain ⟨hello,built⟩ := build_offer cap pref demand
  refine ⟨hello,?_,built⟩
  rw [rebuild,unpack_sent env hu demand]
  apply runDraws_exact.mpr
  have h := built []
  rw [List.append_nil] at h
  exact h

@[expose] public def idealReplies (p : PublicInput) (bs : Bytes) : List Reply :=
  (replay bs (schedule p.cfg)).map fun r => ((r.source,r.count),r.answer)

public theorem unpack_supplied (env : Conditional.Environment d plan en q)
    (hu : d.law.support u) (n : Nat) (bs : Bytes) :
    unpack (supplied d plan en u n bs) =
      if (requests (d.publicInput u).cfg).length ≤ n then
        some (d.publicInput u,d.server.credential (d.initial u),serviceTape d plan u,
          idealReplies (d.publicInput u) bs)
      else none := by
  rw [supplied,unpack,read_aux env hu]
  simp only [Bind.bind,Option.bind,schedule,read_ideal]
  by_cases room : (requests (d.publicInput u).cfg).length ≤ n
  · rw [ite_eq_left room,ite_eq_left room]
    rfl
  rw [ite_eq_right room,ite_eq_right room]

public theorem rebuild_supplied (env : Conditional.Environment d plan en q)
    (hu : d.law.support u) {offer : Hello × Bytes} :
    rebuild (supplied d plan en u n bs) = some offer ↔
      (requests (d.publicInput u).cfg).length ≤ n ∧
      Runs (buildClientHello (d.publicInput u).cfg)
        ((replay bs (schedule (d.publicInput u).cfg)).map Receipt.event) offer [] := by
  rw [rebuild,unpack_supplied env hu]
  split
  · rename_i ok
    rw [and_iff_right ok]
    change runDraws (idealReplies (d.publicInput u) bs) (buildClientHello (d.publicInput u).cfg) = _ ↔ _
    rw [runDraws_exact,idealReplies,List.map_map]
    rfl
  · rename_i fail
    simp [fail]

end TlsAuthentication.Foundations.Generator.Machine
