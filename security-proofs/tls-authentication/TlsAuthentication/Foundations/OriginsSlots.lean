module

public import TlsAuthentication.Foundations.Service
import all tls.Wire
import all tls.Records.Protection

/-!
# A causal invariant for each open server slot

Before a retry, all its input is buffered and no output has been sent.
After a retry the exact first input and reply are preserved as a history
prefix, and all later input is the current buffer.
-/

namespace TlsAuthentication.Foundations.Origins
open Targets Experiment Spec.TlsConn Spec.Tlsext Service

public theorem input_append (id : Nat) (left right : History) :
    inputFor id (left ++ right) = inputFor id left ++ inputFor id right :=
  List.flatMap_append

public theorem output_append (id : Nat) (left right : History) :
    outputFor id (left ++ right) = outputFor id left ++ outputFor id right :=
  List.flatMap_append

@[expose] public def Pending (h : History) (id : Nat) (slot : Slot) : Prop :=
  match slot.retry with
  | none => inputFor id h = slot.pending ∧ outputFor id h = []
  | some (first,hrr) =>
    ∃ early late, h = early ++ late ∧
      ClearRecords (inputFor id early) (Wire.bytes first) ∧
      ClearRecords (outputFor id early) (Wire.bytes hrr.toHandshake) ∧
      inputFor id late = slot.pending ∧ outputFor id late = []

variable {h delta : History} {id : Nat} {slot : Slot}

/-- Only this slot's bytes affect its pending state. -/
public theorem Pending.push (p : Pending h id slot) {packet : Bytes}
    (i : inputFor id delta = packet) (o : outputFor id delta = []) :
    Pending (h ++ delta) id {slot with pending := slot.pending ++ packet} := by
  unfold Pending at p ⊢
  dsimp only
  split at p
  · exact ⟨by rw [input_append,p.1,i], by rw [output_append,p.2,o]; rfl⟩
  · obtain ⟨early,late,rfl,first,hrr,inp,out⟩ := p
    exact ⟨early,late ++ delta,List.append_assoc ..,first,hrr,
      by rw [input_append,inp,i],by rw [output_append,out,o]; rfl⟩

public theorem Pending.keep (p : Pending h id slot)
    (i : inputFor id delta = []) (o : outputFor id delta = []) :
    Pending (h ++ delta) id slot := by
  simpa using p.push i o

private theorem clear_record (m : Handshake)
    (size : (Wire.bytes m).length ≤ Spec.Tlsrecord.maxPlaintextLength) :
    ClearRecords (clear m) (Wire.bytes m) := by
  have small : (Wire.bytes m).length < 65536 := Nat.lt_of_le_of_lt size (by decide)
  have raw := ClearRecords.handshake (version := ProtocolVersion.tls1_2) small .nil
  simpa only [List.append_nil,clear] using raw

public theorem Pending.retry (p : Pending h id slot) {first : Handshake} {hrr : Incoming}
    (step : RetryStep slot first hrr) :
    Pending (h ++ [.output id (clear hrr.toHandshake)]) id {retry := some (first,hrr)} := by
  obtain ⟨noRetry,read,size,_⟩ := step
  unfold Pending at p
  rw [noRetry] at p
  refine ⟨_,[],(List.append_nil _).symm,?_,?_,rfl,rfl⟩
  · rw [input_append, p.1]
    simpa only [show inputFor id [.output id (clear hrr.toHandshake)] = [] from rfl,
      List.append_nil] using read
  · rw [output_append, p.2,List.nil_append]
    simpa [outputFor] using clear_record hrr.toHandshake size

private theorem clear_append {a b x y : Bytes}
    (l : ClearRecords a x) (r : ClearRecords b y) : ClearRecords (a ++ b) (x ++ y) := by
  induction l with
  | nil => exact r
  | handshake size _ ih =>
    rw [List.append_assoc,List.append_assoc]
    exact .handshake size ih
  | other allowed size _ ih =>
    rw [List.append_assoc]
    exact .other allowed size ih

/-- Retain both the exact segmented request and the complete clear server prefix. -/
public theorem Pending.hellos (p : Pending h id slot) (d : Draft)
    (hello signature finished : Incoming)
    (read : ClearRecords slot.pending (Wire.bytes d.offer))
    (size : (Wire.bytes hello.toHandshake).length ≤ Spec.Tlsrecord.maxPlaintextLength) :
    let b := flight slot d hello signature finished
    ReceivedOffer id h b ∧
      ClearRecords (outputFor id h ++ clear hello.toHandshake) b.inboundClear := by
  have one := clear_record hello.toHandshake size
  unfold Pending at p
  split at p
  · rename_i noRetry
    simp only [flight,ReceivedOffer,Wire.outboundClear,Wire.inboundClear,noRetry,
      Option.map_none,Option.getD_none,Option.toList_none,List.flatMap_nil,
      List.append_nil,List.nil_append]
    exact ⟨⟨_,[],by rw [p.1,List.append_nil],read⟩,by rw [p.2]; exact one⟩
  · rename_i first hrr retry
    obtain ⟨early,late,rfl,firstOk,hrrOk,i,o⟩ := p
    simp only [flight,ReceivedOffer,Wire.inboundClear,retry,Option.map_some,
      Option.getD_some,Option.toList_some,List.flatMap_cons,List.flatMap_nil,
      List.append_nil,output_append,o]
    exact ⟨⟨early,late,_,[],rfl,firstOk,hrrOk,by rw [i,List.append_nil],read⟩,
      clear_append hrrOk one⟩

end TlsAuthentication.Foundations.Origins
