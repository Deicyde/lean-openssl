module

public import TlsAuthentication.Foundations.DrawFlight
public import TlsAuthentication.Foundations.ShapeIndependent
import all TlsAuthentication.Foundations.ShapeIndependent
import all TlsAuthentication.Foundations.OriginsWire
import all TlsAuthentication.Targets.Records
import all TlsAuthentication.Targets.Client
import all tls.Connection.State
import all Spec

/-!
# Agreement on both messages of a retry

The observed events determine whether a retry occurred. Recover the retry
and its answer from the respective clear streams, independently of how
much trailing data either record interpretation leaves unconsumed.
-/

namespace TlsAuthentication.Targets
open Spec.TlsConn Spec.Tlsext Composition Experiment Foundations.Origins

variable {addr : Vector UInt8 4} {r r' : Recorder} {x : Sample} {v : Observation}
  {last last' : State} {t t' : Trace} {b b' : Wire} {w w' : Flight}

private theorem same_clear {a b x y left right : Bytes} (l : ClearRecords a left)
    (r : ClearRecords b right) (same : a ++ x = b ++ y) :
    ∃ u v, left ++ u = right ++ v := by
  let n := (a ++ x).length
  obtain ⟨u,hu⟩ := scan_prefix l x n (by
    unfold n; rw [List.length_append]; exact Nat.le_add_right _ _)
  obtain ⟨v,hv⟩ := scan_prefix r y n (by
    unfold n; rw [same,List.length_append]; exact Nat.le_add_right _ _)
  rw [same,hv] at hu
  exact ⟨u,v,hu.symm⟩

public theorem Captured.agree_retry (h : Captured r addr x v last t b w)
    (h' : Captured r' addr x v last' t' b' w') (bio : b.FromBIO v last w)
    (bio' : b'.FromBIO v last' w') :
    b.retry.map (fun pair => (pair.1.toHandshake, pair.2)) =
      b'.retry.map (fun pair => (pair.1.toHandshake, pair.2)) := by
  have mode := h.direct_iff.trans h'.direct_iff.symm
  cases left : b.retry <;> cases right : b'.retry
  · rfl
  · cases (mode.mp left).symm.trans right
  · cases (mode.mpr right).symm.trans left
  have same := h.1.unique h'.1
  subst last'
  obtain ⟨_,_,_,_,fed,received,_,drained,sent⟩ := bio
  obtain ⟨_,_,_,_,fed',received',_,drained',sent'⟩ := bio'
  rw [List.append_assoc] at fed fed'
  obtain ⟨_,_,server⟩ := same_clear received received' (fed.symm.trans fed')
  obtain ⟨_,_,client⟩ := same_clear sent sent' (drained.symm.trans drained')
  simp only [Wire.inboundClear,Wire.outboundClear,left,right,Option.toList_some,
    List.flatMap_cons,List.flatMap_nil,List.append_nil,List.append_assoc] at server client
  simp only [Option.map_some,Option.some.injEq,Prod.mk.injEq]
  exact ⟨(split_message server).1,(split_message (split_message client).2).1⟩

end TlsAuthentication.Targets
