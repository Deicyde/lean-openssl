module

public import TlsAuthentication.Foundations.ShapeAction
public import TlsAuthentication.Foundations.Shape
import all TlsAuthentication.Foundations.Framing
import all tls.Records.Protection
import all tls.ClientComp

/-! # Recovering the exact clear client messages from the output BIO -/

namespace TlsAuthentication.Targets.Recorder
open Spec.TlsConn Spec.Tlsext Foundations

variable {cfg : Config} {xs : Trace} {out : Bytes} {keys : Option TrafficKeys} {ccs : Bool}
  {b : Wire} {w : Flight}

private theorem sent {body : Bytes} {flag : Bool}
    (h : WriteRun none flag (.action (.send [body]) () :: xs) out keys ccs)
    (small : flag = false → body.length < 65536) :
    ∃ raw rest, out = raw ++ rest ∧ ClearRecords raw body ∧
      WriteRun none flag xs rest keys ccs := by
  cases h with
  | cons step tail =>
    obtain ⟨packet, rfl, rfl⟩ :=
      step rfl (by intro eq m mem; obtain rfl := List.mem_singleton.mp mem; exact small eq)
    exact ⟨_, _, rfl, by simpa only [List.flatten_cons,List.flatten_nil,List.append_nil]
      using packet, tail⟩

private theorem incoming {m : Incoming} {flag : Bool}
    (h : WriteRun none flag (.incoming m :: xs) out keys ccs) :
    WriteRun none flag xs out keys ccs := by
  cases h with
  | cons step tail =>
    obtain ⟨rfl, rfl, rfl⟩ := step
    exact tail

private theorem ccs_prefix
    (h : WriteRun none false (.action .sendChangeCipherSpec () :: xs) out keys ccs) :
    ∃ raw rest, out = raw ++ rest ∧ ClearRecords raw [] ∧
      WriteRun none true xs rest keys ccs := by
  cases h with
  | cons step tail =>
    obtain ⟨packet, rfl, rfl⟩ := step
    exact ⟨_, _, rfl, packet, tail⟩

private theorem clear_prefix (h : WriteRun none false (preludeSteps b ++ xs) out keys ccs)
    (small : (Wire.bytes b.clientHello).length < 65536) :
    ∃ outgoing rest, out = outgoing ++ rest ∧ ClearRecords outgoing b.outboundClear := by
  unfold preludeSteps at h
  unfold Wire.outboundClear
  rw [List.append_assoc, List.append_assoc, List.singleton_append] at h
  obtain ⟨first, rest, rfl, sentFirst, more⟩ := sent h (fun _ => small)
  cases retry : b.retry with
  | none =>
    exact ⟨first, rest, rfl, by simpa using sentFirst⟩
  | some p =>
    obtain ⟨server, second⟩ := p
    rw [retry] at more
    simp only [Option.toList_some, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, List.cons_append, List.nil_append] at more ⊢
    obtain ⟨ccsBytes, next, rfl, sentCCS, tail⟩ := ccs_prefix (incoming more)
    obtain ⟨last, rest, rfl, sentSecond, _⟩ := sent tail (by intro h; cases h)
    refine ⟨first ++ (ccsBytes ++ last), rest, by simp only [List.append_assoc], ?_⟩
    exact sentFirst.append (sentCCS.append sentSecond)

public theorem Written.finish (h : Written xs out keys ccs)
    (run : Runs (handshake cfg) xs () []) (extract : extractFlight xs = some (b,w))
    (frame : firstHelloSize cfg ≤ 2^14) :
    ∃ outgoing rest, out = outgoing ++ rest ∧ ClearRecords outgoing b.outboundClear := by
  obtain ⟨_, shape, _, _⟩ := handshake_shape run extract
  unfold Written at h
  rw [shape, List.append_assoc, List.append_assoc] at h
  apply clear_prefix h
  obtain ⟨_, _, chosen, _, _, _, _, _, checked⟩ := handshake_extracted run
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (extract.symm.trans chosen))
  obtain ⟨_, _, _, _, _, _, _, _, _, _, ⟨_, neg⟩, _⟩ := checked
  obtain ⟨_, _, ⟨_, _, built, _⟩, _⟩ := neg
  exact Nat.lt_of_le_of_lt (Nat.le_trans (Framing.initial_size built) frame) (by decide)

end TlsAuthentication.Targets.Recorder
