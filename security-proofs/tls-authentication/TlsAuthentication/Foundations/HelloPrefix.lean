module

public import TlsAuthentication.Foundations.DrawBoundary
public import TlsAuthentication.Foundations.HelloDemand
public import TlsAuthentication.Foundations.SignedAgreementClear
import all TlsAuthentication.Targets.Client
import all TlsAuthentication.Execution
import all tls.ClientComp
import all tls.Messages.KeyExchange
import all tls.Connection.State
import all Spec

/-! # Determinacy of the effective offer and its private key material -/

namespace TlsAuthentication.Targets.Recorder.Progress
open Spec.TlsConn Spec.Tlsext Composition Experiment Foundations

variable {α : Type} {p : ClientComp α} {a a' : α} {t t' tail tail' : Trace}

private theorem retarget (h : Runs p t a tail) (end' : Trace) {pre : Trace}
    (cut : t = pre ++ tail) : Runs p (pre ++ end') a end' := by
  induction h generalizing pre with
  | done =>
    have len := congrArg List.length cut
    rw [List.length_append] at len
    have e : pre = [] := List.length_eq_zero_iff.mp (by omega)
    rw [e]; exact .done
  | recv m ok rest ih =>
    cases pre with
    | nil =>
      obtain ⟨xs,eq⟩ := rest.suffix
      rw [List.nil_append] at cut
      rw [← cut] at eq
      have := congrArg List.length eq
      simp only [List.length_cons,List.length_append] at this
      omega
    | cons x xs =>
      obtain ⟨rfl,e⟩ := List.cons.inj cut
      exact .recv m ok (ih e)
  | act r rest ih =>
    cases pre with
    | nil =>
      obtain ⟨xs,eq⟩ := rest.suffix
      rw [List.nil_append] at cut
      rw [← cut] at eq
      have := congrArg List.length eq
      simp only [List.length_cons,List.length_append] at this
      omega
    | cons x xs =>
      obtain ⟨rfl,e⟩ := List.cons.inj cut
      exact .act r (ih e)

private theorem deterministic (h : Runs p t a tail) (h' : Runs p t a' tail') : a = a' := by
  induction h with
  | done => cases h'; rfl
  | recv _ _ _ ih => cases h' with | recv _ _ rest => exact ih rest
  | act _ _ ih => cases h' with | act _ rest => exact ih rest

public theorem common_run {pre : Trace} (h : Runs p t a tail) (h' : Runs p t' a' tail')
    (cut : t = pre ++ tail) (cut' : t' = pre ++ tail') : a = a' :=
  deterministic (retarget h [] cut) (retarget h' [] cut')

variable {addr : Vector UInt8 4} {r r' : Recorder} {x : Sample} {v : Observation}
  {last last' : State} {b b' : Wire} {w w' : Flight}
  {m m' : Incoming} {pre pre' post post' : Trace}

public theorem matching (h : Captured r addr x v last t b w)
    (h' : Captured r' addr x v last' t' b' w')
    (cut : t = pre ++ .incoming m :: post) (cut' : t' = pre' ++ .incoming m' :: post')
    (index : mark pre = mark pre')
    (same : (replies pre).map Prod.fst = (replies pre').map Prod.fst)
    (short : Small ((replies pre).map Prod.fst)) : replies pre = replies pre' := by
  obtain ⟨s,setup,logged⟩ := h.2.2.1
  obtain ⟨s',setup',logged'⟩ := h'.2.2.1
  rw [setup] at setup'
  cases setup'
  exact logged_prefix logged logged' cut cut' index same short

@[expose] public def sent (bs : Bytes) : Step := .action (.send [bs]) ()

public theorem first_match {a a' : Hello} {out out' : Bytes}
    (h : Captured r addr x v last t b w) (h' : Captured r' addr x v last' t' b' w')
    (limit : firstHelloSize x.config ≤ Spec.Tlsrecord.maxPlaintextLength)
    (run : Runs (buildClientHello x.config) t (a,out) (sent out :: .incoming m :: post))
    (run' : Runs (buildClientHello x.config) t' (a',out') (sent out' :: .incoming m' :: post')) :
    a = a' ∧ ∃ xs : List Reply, xs.map Prod.fst = requests x.config ∧
      t = xs.map event ++ sent out :: .incoming m :: post ∧
      t' = xs.map event ++ sent out' :: .incoming m' :: post' := by
  obtain ⟨xs,cut,e⟩ := first_requests run
  obtain ⟨ys,cut',f⟩ := first_requests run'
  have agree := matching (pre := xs.map event ++ [sent out])
    (pre' := ys.map event ++ [sent out']) (m := m) (m' := m') (post := post) (post' := post')
    h h' (by simpa using cut) (by simpa using cut')
    (by rw [mark_append,mark_append,mark_event,mark_event]; rfl)
    (by rw [replies_append,replies_append,replies_event,replies_event]
        change (xs ++ []).map Prod.fst = (ys ++ []).map Prod.fst
        simp [e,f])
    (by rw [replies_append,replies_event]
        change Small ((xs ++ []).map Prod.fst)
        rw [List.append_nil,e]; exact small_requests limit)
  rw [replies_append,replies_append,replies_event,replies_event] at agree
  change xs ++ [] = ys ++ [] at agree
  simp only [List.append_nil] at agree
  subst ys
  exact ⟨(Prod.mk.inj (common_run run run' cut cut')).1,xs,e,cut,cut'⟩

end TlsAuthentication.Targets.Recorder.Progress
