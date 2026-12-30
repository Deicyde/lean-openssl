module

public import TlsAuthentication.Foundations.ShapeIndependent
import all TlsAuthentication.Foundations.ShapeIndependent
import all TlsAuthentication.Experiment
import all tls.Events
import all Spec

/-!
# Read the accepted public key from server certificate events

Only the leaf certificate of each reported chain is examined. Capture
gives existence and uniqueness of the reported key, so taking the first
successfully parsed leaf key suffices.
-/

namespace TlsAuthentication.Targets.Recorder.Progress
open Spec.TlsConn Composition Experiment

variable {r : Recorder} {addr : Vector UInt8 4} {x : Sample} {v : Observation}
  {last : State} {t : Trace} {b : Wire} {w : Flight}

@[expose] public def eventLeaf : Event → Option Key
  | .serverMessage (.certificate (leaf :: _)) =>
      Spec.Keys.publicKey leaf.tbsCertificate.subjectPublicKeyInfo
  | _ => none

@[expose] public def eventKey (v : Observation) : Option Key :=
  (v.events.filterMap eventLeaf).head?

public theorem reported_iff {events : List Event} {key : Key} :
    ReportedKey events key ↔ key ∈ events.filterMap eventLeaf := by
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨leaf,chain,seen,parsed⟩
    exact ⟨_,seen,parsed⟩
  rintro ⟨event,seen,parsed⟩
  unfold eventLeaf at parsed
  split at parsed
  · exact ⟨_,_,seen,parsed⟩
  · contradiction

public theorem event_key (cap : Captured r addr x v last t b w) :
    eventKey v = some w.key := by
  have present := reported_iff.mp cap.key_event
  rw [eventKey]
  cases eq : v.events.filterMap eventLeaf with
  | nil => rw [eq] at present; contradiction
  | cons key tail =>
    have same : key = w.key := cap.reported_unique (reported_iff.mpr (by
      rw [eq]; exact List.mem_cons_self)) cap.key_event
    rw [same]
    rfl

end TlsAuthentication.Targets.Recorder.Progress
