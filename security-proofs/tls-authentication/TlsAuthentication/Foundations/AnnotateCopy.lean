module

public import TlsAuthentication.Foundations.AnnotateLimit
public import TlsAuthentication.Foundations.PathBound

/-!
# A circuit target containing only the candidate bytes

On the driver's own annotation the length bound is checked separately.
The player has the original zero-query interface, network program and
offset, and must reproduce the same candidate outside metering errors.
-/

namespace TlsAuthentication.Foundations.Authority
open Targets Composition Spec.TlsConn

variable {Ω S : Type} (d : Deployment Ω S) (book : Ω → Authority) (q : Resources) (rec : Recorder)

@[expose] public def OffsetCopies : Prop :=
  ∀ (attack : d.Attacker) (i : Nat), i < 16384 →
    ∃ player, Oracle.Eligible (q.limits 0) player ∧
    ∀ ω, d.law.support ω → ¬ Meter.Overrun d q.draws attack ω →
      ∀ view, execute (spec d.address) (d.game.sample attack ω).input = .done view →
      (Call.connect, Result.ret 1) ∈ view.log →
      ∀ last t b w, Captured rec d.address (d.game.sample attack ω) view last t b w →
        i < w.certificate.body.items.length →
          (Oracle.run player (authorityInput d.game book ω) (fun _ _ => ((), [])) ()).2.left =
            candidateAt w.certificate.body.items i

variable {d book q} {ann : Recorder.Annotation} {e : Advantages}

/-- The declared width condition follows for the actual recorded driver,
including when the copying circuit sees a certificate with no grant. -/
public theorem offset_circuits_iff
    (keep : ∀ ω, d.law.support ω →
      Recorder.Advances d.address ann (Recorder.Total (d.publicInput ω).cfg)) :
    OffsetCircuits d book q (Recorder.instrument ann) ↔
      OffsetCopies d book q (Recorder.instrument ann) := by
  constructor
  · intro h attack i lt
    obtain ⟨player, fit, reads⟩ := h attack i lt
    refine ⟨player, fit, ?_⟩
    intro ω hw within view done yes last t b w cap
    exact (reads ω hw within view done yes last t b w cap).2
  · intro h attack i lt
    obtain ⟨player, fit, reads⟩ := h attack i lt
    refine ⟨player, fit, ?_⟩
    intro ω hw within view done yes last t b w cap
    exact ⟨Recorder.captured_cap (keep ω hw) done cap,
      reads ω hw within view done yes last t b w cap⟩

/-- The reduction no longer asks for the driver's 16 KiB limit as a
simulator premise. It remains necessary to construct the circuits. -/
public theorem authorization_of_copies (clock : d.game.Clock)
    (trust : TrustPolicy d.game book)
    (keep : ∀ ω, d.law.support ω →
      Recorder.Advances d.address ann (Recorder.Total (d.publicInput ω).cfg))
    (copies : OffsetCopies d book q (Recorder.instrument ann))
    (ca : AuthorityIntegrity d.game book (q.limits 0) e.authority)
    (v : VerifiedImplementation d.address) (plan : ServicePlan S) :
    d.game.AuthorizationBound (Recorder.instrument ann) (budget d v plan q e) :=
  authorization_of_circuits clock trust ((offset_circuits_iff keep).mpr copies) ca v plan

end TlsAuthentication.Foundations.Authority
