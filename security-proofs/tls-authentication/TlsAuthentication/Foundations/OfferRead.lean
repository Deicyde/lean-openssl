module

public import TlsAuthentication.Foundations.OfferTransfer
public import TlsAuthentication.Foundations.ShareCasesNegotiated
import all TlsAuthentication.Foundations.ReplayInputBits
import all TlsAuthentication.Foundations.ReplayServer
import all TlsAuthentication.Foundations.OfferTransfer
import all TlsAuthentication.Foundations.CaptureWire
import all TlsAuthentication.Foundations.CaptureBinding
import all TlsAuthentication.Handshake
import all tls.Messages.ClientHello
import all tls.ClientComp

/-! # Initial offer observations under replacement

Even with zero-extension, a failed query cannot impersonate any of the
required replies. Matched bytes reproduce the initial private state.
-/

namespace TlsAuthentication.Foundations.Generator
open Targets Composition Experiment Circuit Spec.TlsConn Spec.TlsClient Recorder.Progress
open Origins.ShareCases (replay)

variable {Ω S : Type} {d : Deployment Ω S} {plan : ServicePlan S} {en : Enrollment Ω}
  {q : Resources} {u v : Ω} {xs : List Reply} {n : Nat} {bs : Bytes}

private theorem decode {ys : List Reply}
    (same : ReplayInput.Same (responses false [] (offerRow 1 ys))
      (masked ((ys.map Prod.fst).map ticket) n bs)) :
    ys.map event = (replay bs ((ys.map Prod.fst).map ticket)).map Receipt.event := by
  induction ys generalizing n bs with
  | nil => rfl
  | cons x xs ih =>
    cases n with
    | zero =>
      have h : true = false := same 0
      contradiction
    | succ n =>
      simp only [masked,List.map_cons,List.length_cons,Nat.succ_sub_succ,List.take_succ_cons,
        offerRow,responses,answer,↓reduceIte,Bool.false_eq_true,List.drop_nil,List.cons_append,
        List.append_assoc] at same
      have tail := (ReplayInput.cons same).2
      obtain ⟨reply,rest⟩ := ReplayInput.octetList tail
      rw [List.map_cons,List.map_cons,List.map_cons,replay,List.map_cons]
      rw [ih (n := n) (bs := bs.drop x.1.2) rest,event,reply]
      rfl

@[expose] public def sent (d : Deployment Ω S) (plan : ServicePlan S) (en : Enrollment Ω)
    (u : Ω) (xs : List Reply) :=
  Probe.aux d plan en u ++ responses false [] (offerRow 1 xs)

@[expose] public def supplied (d : Deployment Ω S) (plan : ServicePlan S) (en : Enrollment Ω)
    (v : Ω) (n : Nat) (bs : Bytes) :=
  Probe.aux d plan en v ++ masked (schedule (d.publicInput v).cfg) n bs

public theorem decode_offer (env : Conditional.Environment d plan en q)
    (hu : d.law.support u) (hv : d.law.support v)
    (demand : xs.map Prod.fst = requests (d.publicInput u).cfg)
    (same : ReplayInput.Same (sent d plan en u xs) (supplied d plan en v n bs)) :
    d.publicInput u = d.publicInput v ∧ serviceTape d plan u = serviceTape d plan v ∧
    xs.map event = (replay bs (schedule (d.publicInput v).cfg)).map Receipt.event := by
  simp only [sent,supplied,Probe.aux,List.append_assoc] at same
  obtain ⟨profile,_,more⟩ := env.registry.replay_prefix hu hv same
  obtain ⟨tapes,tail⟩ := ReplayInput.octetList more
  refine ⟨profile,tapes,?_⟩
  rw [schedule,← profile,← demand] at tail ⊢
  exact decode tail

private theorem shift_tail {α : Type} {p : ClientComp α} {x : α} {t u : Trace}
    (run : Runs p t x u) (pre : Trace) (eq : t = pre ++ u) (tail : Trace) :
    Runs p (pre ++ tail) x tail := by
  induction run generalizing pre with
  | done =>
    have nil := List.append_cancel_right (eq.symm.trans (List.nil_append _).symm)
    rw [nil]
    exact .done
  | recv m ok rest ih =>
    cases pre with
    | nil =>
      obtain ⟨r,rfl⟩ := rest.suffix
      have h := congrArg List.length eq
      simp only [List.length_cons,List.length_append,List.length_nil] at h
      omega
    | cons z zs =>
      obtain ⟨rfl,h2⟩ := List.cons.inj eq
      exact .recv m ok (ih _ h2)
  | act r rest ih =>
    cases pre with
    | nil =>
      obtain ⟨r,rfl⟩ := rest.suffix
      have h := congrArg List.length eq
      simp only [List.length_cons,List.length_append,List.length_nil] at h
      omega
    | cons z zs =>
      obtain ⟨rfl,h2⟩ := List.cons.inj eq
      exact .act r (ih _ h2)

private theorem rebase {cfg : Config} {t u : Trace} {h : Hello} {b : Bytes}
    (built : Runs (buildClientHello cfg) t (h,b) u)
    (pref : xs.map event <+: t) (demand : xs.map Prod.fst = requests cfg) (tail : Trace) :
    Runs (buildClientHello cfg) (xs.map event ++ tail) (h,b) tail := by
  obtain ⟨ys,eq,layout⟩ := first_requests built
  have len := congrArg List.length (demand.trans layout.symm)
  simp only [List.length_map] at len
  obtain ⟨extra,pre⟩ := pref
  have left := congrArg (List.take xs.length) (pre.trans eq)
  have lx : (xs.map event).length = xs.length := List.length_map _
  have ly : (ys.map event).length = xs.length := (List.length_map _).trans len.symm
  rw [List.take_left' lx,List.take_left' ly] at left
  rw [left]
  exact shift_tail built _ eq tail

public theorem build_offer {x : Sample} {view : Observation} {last : Spec.TlsConn.State}
    {t : Trace} {b : Wire} {w : Flight} {addr : Vector UInt8 4}
    (cap : Captured (Recorder.instrument Recorder.actual) addr x view last t b w)
    (pref : xs.map event <+: t) (demand : xs.map Prod.fst = requests x.config) :
    ∃ hello, ∀ tail, Runs (buildClientHello x.config) (xs.map event ++ tail)
      (hello, Wire.bytes b.clientHello) tail := by
  have body := cap.2.2.2.2.2.2.1
  obtain ⟨_, _, _, _, _, _, _, _, _, _, ⟨_, _, _, ⟨hello, _, built, _⟩, _⟩, _⟩ := body
  exact ⟨hello,rebase built pref demand⟩

end TlsAuthentication.Foundations.Generator
