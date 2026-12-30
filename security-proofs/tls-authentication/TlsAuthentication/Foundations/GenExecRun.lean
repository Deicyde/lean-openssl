module

public import TlsAuthentication.Foundations.OfferRead
public import TlsAuthentication.Foundations.DriverOffer
import all TlsAuthentication.Execution
import all TlsAuthentication.Foundations.DrawDemand
import all TlsAuthentication.Foundations.HelloSecret
import all tls.ClientComp
import all tls.Random

/-! # Executing the initial program on an exact reply sequence

A reply can advance a draw only if its source and request size match.
The operational relation records returned bytes verbatim. Byte lengths
are a separate property of the supplying machine.
-/

namespace TlsAuthentication.Foundations.Generator.Machine
open Targets Composition Experiment Circuit Spec.TlsConn Recorder.Progress

variable {α : Type} {xs : List Reply} {p : ClientComp α} {a : α}

/-- Run precisely the given draws. A skipped or extra request fails. -/
@[expose] public def runDraws : List Reply → ClientComp α → Option α
  | [], .pure v => some v
  | (req,bs) :: ys, .action (.draw src n) k =>
    if req = (src,n) then runDraws ys (k bs) else none
  | _, _ => none

public theorem runDraws_sound (ok : runDraws xs p = some a) (tail : Trace) :
    Runs p (xs.map event ++ tail) a tail := by
  induction xs generalizing p with
  | nil =>
    cases p <;> simp [runDraws] at ok
    subst a
    exact .done
  | cons x xs ih =>
    obtain ⟨req,bs⟩ := x
    cases p with
    | action op k =>
      cases op <;> simp only [runDraws,reduceCtorEq] at ok
      split at ok
      · subst req
        exact Runs.act (next := k) (op := .draw _ _) bs (ih ok)
      contradiction
    | _ => simp [runDraws] at ok

public theorem runDraws_exact :
    runDraws xs p = some a ↔ Runs p (xs.map event) a [] := by
  constructor
  · intro ok
    simpa only [List.append_nil] using runDraws_sound ok []
  intro h
  induction xs generalizing p with
  | nil =>
    cases h
    rfl
  | cons x xs ih =>
    obtain ⟨⟨src,n⟩,bs⟩ := x
    rw [List.map_cons,event] at h
    cases h with
    | act _ next =>
      rw [runDraws,ite_eq_left rfl]
      exact ih next

end TlsAuthentication.Foundations.Generator.Machine
