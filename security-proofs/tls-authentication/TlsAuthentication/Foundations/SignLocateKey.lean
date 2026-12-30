module

public import TlsAuthentication.Foundations.SignPacketRead
public import TlsAuthentication.Foundations.SignHandleIndex
public import TlsAuthentication.Foundations.CaPathScan
public import TlsAuthentication.Foundations.CaPathCut
import all TlsAuthentication.Foundations.CaptureBinding
import all TlsAuthentication.Foundations.ReplayInputPublic
import all TlsAuthentication.Foundations.SignatureInput

/-!
# Selecting a terminal handle by the received leaf key

The scanner reads the first CertificateEntry from the actual received
body. The selected directory row need not be the policy's handle when
several rows refer to the same key. Its key is identical, and lookup can
use just the certificate indices and the public DER list.
-/

namespace TlsAuthentication.Foundations.Signatures.Order.SignPacket
open Targets Composition Experiment Online
open Authority.Cut (scan scan_exact)

variable {Ω S : Type} {d : Deployment Ω S} {plan : ServicePlan S} {en : Enrollment Ω}
  {q : Resources} {a : d.Attacker} {z : Advice d}

@[expose] public def bodyKey (body : Bytes) : Option Key :=
  match (scan body).map Prod.fst with
  | [] => none
  | leaf :: _ => Spec.Keys.publicKey leaf.tbsCertificate.subjectPublicKeyInfo

@[expose] public def streamKey (b : Wire) : Option Key := bodyKey b.certificate.body.items

public theorem captured_key {r : Recorder} {addr : Vector UInt8 4} {x : Sample}
    {v : Observation} {last : Spec.TlsConn.State} {t : Trace} {b : Wire} {w : Flight}
    (cap : Captured r addr x v last t b w) : streamKey b = some w.key := by
  have checks := cap.2.2.2.2.2.2.1
  have same := (Recorder.same_messages cap.2.2.2.2.1 checks).1
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,accepted,_⟩ := checks
  obtain ⟨_,_,_,parsed,key,_⟩ := accepted
  rw [streamKey,← same,bodyKey,(scan_exact parsed).1]
  exact key

public theorem stream_key (env : Conditional.Environment d plan en q)
    (u : Supported d plan q a z) :
    ∃ k, streamKey (stream u) = some k ∧
      Source.keyAt (d.publicInput u.val) (needed a.val.length u).index = some k := by
  obtain ⟨fixed,_,x,run,yes,_,last,t,b,w,cap,allow,_⟩ := u.property.2
  have trace : Recorded d plan a z u.val x w := ⟨u.property.1,fixed,run,yes,last,t,b,cap⟩
  refine ⟨w.key,?_,?_⟩
  · rw [stream_eq u run cap]
    exact captured_key cap
  rw [needed,live,Synthesis.tape_eq _ u.property.2 run]
  exact Source.keyAt_eq.mpr (policy_final env trace allow).1

@[expose] public def firstSlot (directory : List Grant) (key : Option Key) : Nat :=
  directory.findIdx fun g => decide (some g.key = key)

@[expose] public noncomputable def selectedSlot (u : Supported d plan q a z) : Nat :=
  firstSlot (d.publicInput u.val).directory (streamKey (stream u))

/-- A matching row exists, and no earlier row has this key. -/
public theorem selected_first (env : Conditional.Environment d plan en q)
    (u : Supported d plan q a z) :
    selectedSlot u < (d.publicInput u.val).directory.length ∧
    Source.keyAt (d.publicInput u.val) (selectedSlot u) = streamKey (stream u) ∧
    ∀ j, j < selectedSlot u → Source.keyAt (d.publicInput u.val) j ≠ streamKey (stream u) := by
  obtain ⟨k,leaf,found⟩ := stream_key env u
  obtain ⟨g,hg,matchKey⟩ := Source.keyAt_eq.mp found
  have lt : selectedSlot u < (d.publicInput u.val).directory.length := by
    apply List.findIdx_lt_length_of_exists
    exact ⟨g,List.mem_of_getElem? hg,decide_eq_true ((congrArg some matchKey).trans leaf.symm)⟩
  let test (g : Grant) := decide (some g.key = streamKey (stream u))
  obtain ⟨hit,prior⟩ := (List.findIdx_eq (p := test) lt).mp rfl
  refine ⟨lt,?_,?_⟩
  · rw [Source.keyAt,List.getElem?_eq_getElem lt,Option.map_some]
    exact of_decide_eq_true hit
  intro j before
  rw [Source.keyAt,List.getElem?_eq_getElem (Nat.lt_trans before lt),Option.map_some]
  exact of_decide_eq_false (prior j before)

public theorem selected_bound (env : Conditional.Environment d plan en q)
    (u : Supported d plan q a z) :
    selectedSlot u ≤ q.endpoint ∧
    Source.keyAt (d.publicInput u.val) (selectedSlot u) =
      Source.keyAt (d.publicInput u.val) (needed a.val.length u).index := by
  obtain ⟨k,leaf,found⟩ := stream_key env u
  obtain ⟨lt,key,_⟩ := selected_first env u
  exact ⟨Nat.le_trans (Nat.le_of_lt lt) (directory_length env.cost u.property.1),
    key.trans (leaf.trans found.symm)⟩

/-- A lookup with only the encoded directory fields and the received
Certificate body as inputs. -/
public def publishedSlot (certs : List Bytes) (indices : List Nat) (body : Bytes) : Nat :=
  (indices.map (ReplayInput.lookup certs)).findIdx fun key => decide (key = bodyKey body)

public theorem selected_public (env : Conditional.Environment d plan en q)
    (u : Supported d plan q a z) :
    selectedSlot u = publishedSlot (d.publicInput u.val).publicCertificates
      ((d.publicInput u.val).directory.map Grant.certificateIndex)
      (stream u).certificate.body.items := by
  let p := d.publicInput u.val
  have eq : (p.directory.map Grant.certificateIndex).map (ReplayInput.lookup p.publicCertificates) =
      p.directory.map (fun g => some g.key) := by
    rw [List.map_map]
    apply List.map_congr_left
    intro g hg
    exact at_index (env.registry.handles u.val u.property.1).1 g hg
  rw [publishedSlot,eq,List.findIdx_map]
  rfl

end TlsAuthentication.Foundations.Signatures.Order.SignPacket
