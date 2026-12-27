module

public import TlsAuthentication.Foundations.Service
import TlsAuthentication.Witness.ClientFinish
import all tls.Wire
import all tls.WireTheorems
import all tls.Wire.Presentation
import all tls.Wire.PresentationTheorems

/-!
# Uniqueness of the two public hello streams

On a retry the first offer appears in the transcript only as a digest.
Recover the original offer directly from the input records in the history.
This avoids any injectivity assumption about hashing.
-/

namespace TlsAuthentication.Foundations.Origins
open Targets Experiment Spec.TlsConn Spec.Tlsext Spec.Tlsext.Presentation

private def scan : Nat → Bytes → Bytes
  | 0, _ => []
  | n + 1, kind :: _ :: _ :: hi :: lo :: rest =>
    let len := hi.toNat * 256 + lo.toNat
    (if kind = ContentType.handshake then rest.take len else []) ++ scan n (rest.drop len)
  | _ + 1, _ => []

private theorem scan_plain (kind : ContentType) (version : UInt16) (body rest : Bytes)
    (size : body.length < 65536) (n : Nat) :
    scan (n+1) (plain kind version body ++ rest) =
      (if kind = ContentType.handshake then body else []) ++ scan n rest := by
  have len : (UInt8.ofNat (body.length / 256)).toNat * 256 +
      (UInt8.ofNat body.length).toNat = body.length := by
    rw [UInt8.toNat_ofNat', UInt8.toNat_ofNat']
    omega
  simp only [plain, List.cons_append, List.nil_append, scan, len, List.take_left, List.drop_left]

private theorem scan_prefix {raw msgs : Bytes} (ok : ClearRecords raw msgs)
    (more : Bytes) (n : Nat) (enough : raw.length ≤ n) :
    ∃ extra, scan n (raw ++ more) = msgs ++ extra := by
  induction ok generalizing n with
  | nil => exact ⟨_, rfl⟩
  | @handshake ver body rest out size tail ih =>
    simp only [plain, List.length_append, List.length_cons, List.length_nil] at enough
    cases n with
    | zero => omega
    | succ n =>
      obtain ⟨extra, eq⟩ := ih n (by omega)
      exact ⟨extra, by rw [List.append_assoc,scan_plain _ _ _ _ size,ite_eq_left rfl,eq,
        List.append_assoc]⟩
  | @other kind ver body rest out allowed size tail ih =>
    simp only [plain, List.length_append, List.length_cons, List.length_nil] at enough
    cases n with
    | zero => omega
    | succ n =>
      obtain ⟨extra, eq⟩ := ih n (by omega)
      have skip : kind ≠ ContentType.handshake := by
        rcases allowed with rfl | rfl <;> decide
      exact ⟨extra, by rw [List.append_assoc,scan_plain _ _ _ _ size,ite_eq_right skip,
        List.nil_append,eq]⟩

private theorem split_message {a b : Handshake} {x y : Bytes}
    (same : Wire.bytes a ++ x = Wire.bytes b ++ y) : a = b ∧ x = y := by
  have left : decode (α := Handshake) (Wire.bytes a ++ x) = some (a,x) := by
    apply (LawfulCodec.decode_eq_some_iff _ _ _).mpr
    rw [Witness.Site.Direct.encoded]
  have right : decode (α := Handshake) (Wire.bytes b ++ y) = some (b,y) := by
    apply (LawfulCodec.decode_eq_some_iff _ _ _).mpr
    rw [Witness.Site.Direct.encoded]
  rw [same, right] at left
  exact Prod.mk.inj (Option.some.inj left.symm)

private theorem first_offer {id : Nat} {peer : ServerSend} {b : Wire} {h : History}
    (issued : Issued h id peer b) (retry : b.retry ≠ none) :
    ∃ tail, scan (inputFor id h).length (inputFor id h) = Wire.bytes b.clientHello ++ tail := by
  obtain ⟨_,_,_,_,_,pre,between,after,op,cv,reply,rfl,received,_⟩ := issued
  unfold ReceivedOffer at received
  split at received
  · contradiction
  obtain ⟨first,later,raw,rest,rfl,clear,_⟩ := received
  simp only [inputFor, List.flatMap_append, List.append_assoc]
  apply scan_prefix clear
  rw [List.length_append]
  exact Nat.le_add_right _ _

private theorem distinct {a b : Wire} {hrr : Incoming} {second : Handshake}
    (suite : Spec.Tls13.Suite) (valid : a.Valid)
    (direct : a.retry = none) (retry : b.retry = some (hrr,second)) :
    a.helloBytes suite ≠ b.helloBytes suite := by
  intro h
  have tag := valid.1
  simp only [Wire.helloBytes,direct,retry,Wire.bytes,Wire.frame,
    List.cons_append,List.cons.injEq,tag] at h
  exact (by decide : HandshakeType.client_hello ≠ (254 : UInt8)) h.1

/-- Any two descriptions of the same completed server session select exactly
the same bytes for key exchange, even if the first ClientHello was hashed. -/
public theorem streams {id : Nat} {peer : ServerSend} {h : History} {a b : Wire}
    (p : Issued h id peer a) (q : Issued h id peer b) :
    a.outboundClear = b.outboundClear ∧ a.inboundClear = b.inboundClear := by
  have eq := p.2.2.2.1.symm.trans q.2.2.2.1
  cases ha : a.retry with
  | none =>
    cases hb : b.retry with
    | none =>
      simp only [Wire.helloBytes,ha,hb] at eq
      obtain ⟨first,last⟩ := split_message eq
      simp [Wire.outboundClear, Wire.inboundClear,ha,hb,first,last]
    | some y => exact (distinct _ p.1 ha hb eq).elim
  | some x =>
    cases hb : b.retry with
    | none => exact (distinct _ q.1 hb ha eq.symm).elim
    | some y =>
      obtain ⟨u,hu⟩ := first_offer p (by simp [ha])
      obtain ⟨v,hv⟩ := first_offer q (by simp [hb])
      have first := (split_message (hu.symm.trans hv)).1
      simp only [Wire.helloBytes,ha,hb,first,List.append_assoc,List.append_cancel_left_eq] at eq
      obtain ⟨r,remainder⟩ := split_message eq
      obtain ⟨s,t⟩ := split_message remainder
      simp [Wire.outboundClear, Wire.inboundClear,ha,hb,first,r,s,t]

/-- An issued flight has its own Finished entry in the same history. -/
public theorem finish_mem {id : Nat} {peer : ServerSend} {h : History} {b : Wire}
    (issued : Issued h id peer b) : Entry.finish id peer ∈ h := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,rfl,_⟩ := issued
  simp

end TlsAuthentication.Foundations.Origins
