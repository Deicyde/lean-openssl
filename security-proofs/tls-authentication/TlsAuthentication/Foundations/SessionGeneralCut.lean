module

public import TlsAuthentication.Foundations.AlignOmission
public import TlsAuthentication.Foundations.OriginsSession
import all TlsAuthentication.Foundations.AlignOmission
import all TlsAuthentication.Foundations.OriginsWire
import all TlsAuthentication.Foundations.CaptureBinding
import all tls.Messages.Session
import all tls.KeySchedule
import all tls.Wire

/-!
# Framed equality through the certificate

Decode the transcript cut using the wire codec. An ordinary offer and a
synthetic retry prefix have distinct tags. On retry the first offer is
represented by its digest, so its equality is a separate case.
-/

namespace TlsAuthentication.Foundations.Origins
open Targets Composition Experiment Spec.TlsConn Spec.Tlsext Spec.Tls13 Recorder

variable {b c : Wire} {s u : Suite}

public structure CommonMessages (b c : Wire) : Prop where
  first : b.clientHello = c.clientHello
  retry : b.retry.map (fun pair => (pair.1.toHandshake, pair.2)) =
    c.retry.map (fun pair => (pair.1.toHandshake, pair.2))
  server : b.serverHello.toHandshake = c.serverHello.toHandshake
  extensions : b.extensions.toHandshake = c.extensions.toHandshake
  request : b.request.map Incoming.toHandshake = c.request.map Incoming.toHandshake
  certificate : b.certificate.toHandshake = c.certificate.toHandshake

public theorem CommonMessages.with_signature (same : CommonMessages b c)
    (sig : b.signature.toHandshake = c.signature.toHandshake) : Prefix b c :=
  ⟨same.first,same.retry,same.server,same.extensions,same.request,same.certificate,sig⟩

private def finalMessages (b : Wire) : Bytes :=
  Wire.bytes b.serverHello.toHandshake ++
    (Wire.bytes b.extensions.toHandshake ++
    (b.request.toList.flatMap (fun req => Wire.bytes req.toHandshake) ++
      Wire.bytes b.certificate.toHandshake))

private theorem through_eq (b : Wire) (eq : s.hash = u.hash) :
    b.throughCertificate s = offeredBytes b u ++ finalMessages b := by
  rw [Wire.throughCertificate, Wire.beforeCertificate, extends_server, offered_digest b eq]
  simp only [finalMessages,List.append_assoc]

private theorem single_message {a b : Handshake} (same : Wire.bytes a = Wire.bytes b) : a = b :=
  (split_message (x := []) (y := []) (by rw [same])).1

private theorem decode_final (vb : b.Valid) (vc : c.Valid)
    (eq : finalMessages b = finalMessages c) :
    b.serverHello.toHandshake = c.serverHello.toHandshake ∧
    b.extensions.toHandshake = c.extensions.toHandshake ∧
    b.request.map Incoming.toHandshake = c.request.map Incoming.toHandshake ∧
    b.certificate.toHandshake = c.certificate.toHandshake := by
  obtain ⟨hello,cont⟩ := split_message eq
  obtain ⟨ext,tails⟩ := split_message cont
  refine ⟨hello,ext,?_⟩
  cases rb : b.request with
  | none =>
    cases rc : c.request with
    | none =>
      simp only [rb,rc,Option.toList_none,List.flatMap_nil,List.nil_append] at tails
      exact ⟨rfl,single_message tails⟩
    | some req =>
      have a := vb.2.2.2.2.2.1
      have z := vc.2.2.2.2.1 req rc
      simp only [rb,rc,Option.toList_none,Option.toList_some,List.flatMap_nil,List.flatMap_cons,
        List.nil_append,List.append_nil,Wire.bytes,Wire.frame,List.cons_append,List.cons.injEq] at tails
      have ne : HandshakeType.certificate ≠ HandshakeType.certificate_request := by decide
      exact (ne (a.symm.trans (tails.1.trans z))).elim
  | some req =>
    cases rc : c.request with
    | none =>
      have a := vb.2.2.2.2.1 req rb
      have z := vc.2.2.2.2.2.1
      simp only [rb,rc,Option.toList_none,Option.toList_some,List.flatMap_nil,List.flatMap_cons,
        List.nil_append,List.append_nil,Wire.bytes,Wire.frame,List.cons_append,List.cons.injEq] at tails
      have ne : HandshakeType.certificate_request ≠ HandshakeType.certificate := by decide
      exact (ne (a.symm.trans (tails.1.trans z))).elim
    | some req' =>
      simp only [rb,rc,Option.toList_some,List.flatMap_nil,List.flatMap_cons,List.append_nil] at tails
      obtain ⟨ask,cert⟩ := split_message tails
      exact ⟨congrArg some ask,single_message cert⟩

/-- Either the effective histories agree message for message, or both
were retries and the first framed offers differ at one common digest. -/
private theorem read_equal_cut (vb : b.Valid) (vc : c.Valid)
    (same : offeredBytes b s ++ finalMessages b = offeredBytes c s ++ finalMessages c) :
    CommonMessages b c ∨
      (b.retry ≠ none ∧ c.retry ≠ none ∧ Wire.bytes b.clientHello ≠ Wire.bytes c.clientHello ∧
       transcriptHash s (Wire.bytes b.clientHello) = transcriptHash s (Wire.bytes c.clientHello)) := by
  obtain ⟨hello,ext,ask,cert⟩ := decode_final vb vc (after_offer s vb vc same)
  cases hb : b.retry with
  | none =>
    cases hc : c.retry with
    | none =>
      simp only [offeredBytes,hb,hc] at same
      exact .inl ⟨(split_message same).1,by rw [hb,hc],hello,ext,ask,cert⟩
    | some _ =>
      simp only [offeredBytes,hb,hc,Wire.bytes,Wire.frame,List.cons_append,List.cons.injEq,vb.1] at same
      exact False.elim ((by decide : HandshakeType.client_hello ≠ (254 : UInt8)) same.1)
  | some _ =>
    cases hc : c.retry with
    | none =>
      simp only [offeredBytes,hb,hc,Wire.bytes,Wire.frame,List.cons_append,List.cons.injEq,vc.1] at same
      exact False.elim ((by decide : (254 : UInt8) ≠ HandshakeType.client_hello) same.1)
    | some _ =>
      simp only [offeredBytes,hb,hc,List.append_assoc] at same
      obtain ⟨frame,tail⟩ := List.append_inj same (by simp [Wire.frame,transcriptHash])
      obtain ⟨hrr,second⟩ := split_message tail
      have ch := (split_message second).1
      by_cases eq : Wire.bytes b.clientHello = Wire.bytes c.clientHello
      · exact .inl ⟨single_message eq,by simp only [hb,hc,Option.map_some,hrr,ch],hello,ext,ask,cert⟩
      · refine .inr ⟨by simp,by simp,eq,?_⟩
        simpa only [Wire.frame,List.cons_append,List.nil_append,List.drop_succ_cons,List.drop_zero]
          using congrArg (List.drop 4) frame

public theorem matching_cut {left right : Suite} (vb : b.Valid) (vc : c.Valid)
    (hl : left.hash = s.hash) (hr : right.hash = s.hash)
    (eq : b.throughCertificate left = c.throughCertificate right) :
    CommonMessages b c ∨
      (b.retry ≠ none ∧ c.retry ≠ none ∧ Wire.bytes b.clientHello ≠ Wire.bytes c.clientHello ∧
       transcriptHash s (Wire.bytes b.clientHello) = transcriptHash s (Wire.bytes c.clientHello)) := by
  rw [through_eq b hl,through_eq c hr] at eq
  exact read_equal_cut vb vc eq

end TlsAuthentication.Foundations.Origins
