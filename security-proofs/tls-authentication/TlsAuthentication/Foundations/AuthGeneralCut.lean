module

public import TlsAuthentication.Foundations.AuthGeneral
import all TlsAuthentication.Foundations.AuthGeneralBody
import all TlsAuthentication.Foundations.CaptureBinding
import all TlsAuthentication.Assembly
import all TlsAuthentication.Targets.Records
import all tls.Records.Protection
import all tls.Records.Keys
import all tls.ClientComp
import all tls.Wire
import all tls.WireTheorems
import all tls.Wire.Presentation
import all tls.Wire.PresentationTheorems
import all tls.Connection.State
import all tls.Messages.Session
import all Spec

/-!
# Splitting the simulated run before validation

Isolate the original read-key installation and the initial complete
records containing the Certificate. The last such record may also
carry other messages. The split preserves the original sequence
numbers on the unconsumed suffix.
-/

namespace TlsAuthentication.Foundations.Authority.Stream
open Targets Composition Experiment Spec.TlsConn Spec.Tlsext Spec.Tlsext.Presentation Spec.Tlsrecord

variable {sec : Secret} {seq need : Nat} {raw frames : Bytes}

/-- Payload size is already checked by the reference record decoder. -/
private theorem bounded {inner : TLSInnerPlaintext} {iv : 8 ≤ (TrafficKeys.mk sec 0).iv.length}
    (opened : unprotect sec.suite (TrafficKeys.mk sec 0).key (TrafficKeys.mk sec 0).iv
      iv (UInt64.ofNat seq) raw = .ok inner) :
    (if inner.type = ContentType.handshake then inner.content else []).length ≤ 16384 := by
  unfold unprotect at opened
  iterate 8
    split at opened
    · cases opened
  rename_i size
  split at opened
  · cases opened
  split at opened
  · cases opened
  cases opened
  split
  · exact Nat.le_of_not_lt size
  · exact Nat.zero_le _

/-- Stop on the first record completing a given plaintext prefix. -/
public theorem recordCut (records : ProtectedRecords sec seq raw frames)
    (fits : need ≤ frames.length) :
    ∃ first rest payload tail k,
      raw = first ++ rest ∧ frames = payload ++ tail ∧
      need ≤ payload.length ∧ payload.length < need + 16384 ∧
      ProtectedRecords sec seq first payload ∧ ProtectedRecords sec k rest tail := by
  induction records generalizing need with
  | @nil s => exact ⟨[],[],[],[],s,rfl,rfl,fits,by simp,.nil,.nil⟩
  | @ccs s more msgs tail ih =>
    obtain ⟨first,rest,payload,endData,k,rfl,rfl,le,lt,opened,t⟩ := ih fits
    exact ⟨_ ++ first,rest,payload,endData,k,List.append_assoc _ _ _ |>.symm,
      rfl,le,lt,.ccs opened,t⟩
  | @record s one more msgs inner small iv ok typ tail ih =>
    let part := if inner.type = ContentType.handshake then inner.content else []
    change need ≤ (part ++ msgs).length at fits
    rw [List.length_append] at fits
    by_cases zero : need = 0
    · exact ⟨[],_,[],_,s,rfl,rfl,by simp [zero],by simp,.nil,.record small iv ok typ tail⟩
    by_cases complete : need ≤ part.length
    · have bound : part.length ≤ 16384 := bounded ok
      refine ⟨one,more,part,msgs,s+1,rfl,rfl,complete,by omega,?_,tail⟩
      simpa only [List.append_nil] using ProtectedRecords.record small iv ok typ .nil
    obtain ⟨first,rest,payload,endData,k,rfl,rfl,le,lt,opened,t⟩ :=
      ih (need := need-part.length) (by omega)
    exact ⟨one ++ first,rest,part ++ payload,endData,k,(List.append_assoc _ _ _).symm,
      (List.append_assoc _ _ _).symm,by rw [List.length_append]; omega,
      by rw [List.length_append]; omega,.record small iv ok typ opened,t⟩

private theorem filteredCut {α : Type} (keep : α → Bool) {xs ys zs : List α} {e : α}
    (shape : xs.filter keep = ys ++ e :: zs) :
    ∃ before after, xs = before ++ e :: after ∧ before.filter keep = ys ∧
      after.filter keep = zs := by
  induction xs generalizing ys with
  | nil => simp at shape
  | cons a xs ih =>
    rw [List.filter_cons] at shape
    split at shape
    · rename_i yes
      cases ys with
      | nil =>
        obtain ⟨rfl,tail⟩ := List.cons.inj shape
        exact ⟨[],xs,rfl,rfl,tail⟩
      | cons y ys =>
        obtain ⟨rfl,tail⟩ := List.cons.inj shape
        obtain ⟨before,after,rfl,p,q⟩ := ih tail
        exact ⟨a :: before,after,rfl,by simp only [List.filter_cons,yes,↓reduceIte,p],q⟩
    · rename_i no
      obtain ⟨before,after,rfl,p,q⟩ := ih shape
      exact ⟨a :: before,after,rfl,by rw [List.filter_cons,ite_eq_right no,p],q⟩

variable {r : Recorder} {addr : Vector UInt8 4} {x : Sample} {v : Observation}
  {last : State} {t : Trace} {b : Wire} {w : Flight}

public theorem traceCut (cap : Captured r addr x v last t b w) :
    ∃ steps after, t = steps ++ after ∧
      Recorder.visible steps = Recorder.preludeSteps b ++
        [.action (.setReadKeys w.before.serverHandshakeSecret) ()] ∧
      Recorder.protectedSteps b <+: Recorder.visible after := by
  have selected := Recorder.same_extraction cap.2.2.2.2.1 cap.2.2.2.2.2.2.1
  obtain ⟨final,shape,_⟩ := Recorder.handshake_shape cap.2.2.2.2.2.1 selected
  simp only [List.append_assoc,List.singleton_append] at shape
  unfold Recorder.visible at shape
  obtain ⟨before,after,eq,p,q⟩ := filteredCut _ shape
  refine ⟨before ++ [.action (.setReadKeys w.before.serverHandshakeSecret) ()], after,
    by rw [List.append_assoc]; exact eq,?_,⟨_,q.symm⟩⟩
  rw [Recorder.visible_append]
  change Recorder.visible before = _ at p
  rw [p]
  rfl

@[expose] public def throughCert (b : Wire) : Bytes :=
  Wire.bytes b.extensions.toHandshake ++
  (b.request.toList.flatMap fun m => Wire.bytes m.toHandshake) ++
  Wire.bytes b.certificate.toHandshake

private theorem cert_until {b : Wire} {frames : Bytes}
    (valid : b.Valid) (head : throughCert b <+: frames) :
    certificate frames = some b.certificate.body.items := by
  obtain ⟨more,rfl⟩ := head
  have tag : b.certificate.toHandshake.msg_type = HandshakeType.certificate :=
    valid.2.2.2.2.2.1
  cases req : b.request with
  | none =>
    simp only [throughCert, req, Option.toList_none, List.flatMap_nil,
      List.append_nil, List.append_assoc, certificate, parse, Option.bind_eq_bind, Option.bind_some,
      tag, show HandshakeType.certificate ≠ HandshakeType.certificate_request by decide, ↓reduceIte]
  | some m =>
    have request : m.toHandshake.msg_type = HandshakeType.certificate_request :=
      valid.2.2.2.2.1 m req
    simp only [throughCert, req, Option.toList_some, List.flatMap_cons,
      List.flatMap_nil, List.append_nil, List.append_assoc, certificate, parse, Option.bind_eq_bind,
      Option.bind_some,request,tag, ↓reduceIte]


variable {Ω S : Type} {d : Deployment Ω S} {ω : Ω} {a : d.Attacker}
  {plan : ServicePlan S} {en : Enrollment Ω} {q : Resources}

/-- A prefix of the local trace through key installation, and a prefix
of complete records through Certificate, suffice for extraction.
Less than one record of additional handshake plaintext can be needed. -/
public theorem recover_cut (records : d.game.RecordFaithful r)
    (hw : d.law.support ω)
    (done : execute (spec d.address) (d.game.sample a ω).input = .done v)
    (yes : (Call.connect, Result.ret 1) ∈ v.log)
    (cap : Captured r d.address (d.game.sample a ω) v last t b w) :
    ∃ steps clear encrypted extra,
      steps <+: t ∧
      Recorder.visible steps = Recorder.preludeSteps b ++
        [.action (.setReadKeys w.before.serverHandshakeSecret) ()] ∧
      clear ++ encrypted <+: input v ∧
      ClearRecords clear b.inboundClear ∧
      ProtectedRecords w.before.serverHandshakeSecret 0 encrypted (throughCert b ++ extra) ∧
      extra.length < 16384 ∧
      recover d.limits steps (clear ++ encrypted) = some w.certificate.body.items := by
  obtain ⟨steps,after,splitTrace,key,_⟩ := traceCut cap
  obtain ⟨sent,world⟩ := (acceptance_iff (p := (d.game.sample a ω).schedule) (past := [])
    (execute_iff.mp done).1).mpr yes
  obtain ⟨clear,enc,_,_,fed,plain,opened,_⟩ :=
    records a ω v sent last t b w hw done world cap
  change input v = clear ++ enc ++ last.transport.input at fed
  have sub : throughCert b <+: b.encryptedFlight :=
    ⟨_,(List.append_assoc _ _ _).symm⟩
  obtain ⟨first,rest,payload,tail,k,eq,start,le,lt,packets,_⟩ :=
    recordCut opened sub.length_le
  have p : throughCert b <+: payload := by
    rw [start] at sub
    obtain ⟨junk,h⟩ := sub
    have cut := congrArg (List.take (throughCert b).length) h
    rw [List.take_left,List.take_append_of_le_length le] at cut
    rw [cut]
    exact List.take_prefix _ _
  obtain ⟨extra,rfl⟩ := p
  have bytes : clear ++ first <+: input v :=
    ⟨rest ++ last.transport.input, by rw [fed,eq]; simp only [List.append_assoc]⟩
  refine ⟨steps,clear,first,extra,⟨after,splitTrace.symm⟩,key,bytes,plain,packets,
    by rw [List.length_append] at lt; omega,?_⟩
  have enough : (clear ++ first ++ ([] : Bytes)).length / 5 ≤ turns d.limits := by
    have limit : (input v).length ≤ d.limits.work / 24 := observed_feed_capacity d a ω done
    have prefixSize := bytes.length_le
    rw [List.append_nil]
    unfold turns
    omega
  have found := messages plain packets [] enough
  rw [List.append_nil] at found
  have secret : firstKey (Recorder.visible steps) = some w.before.serverHandshakeSecret := by
    rw [key]
    unfold Recorder.preludeSteps
    cases b.retry <;> rfl
  have wire := cap.2.2.2.2.1
  obtain ⟨cert,_,_⟩ := Recorder.same_messages wire cap.2.2.2.2.2.2.1
  simp only [recover,secret,Option.bind_eq_bind,Option.bind_some,project,cert]
  exact cert_until (Recorder.valid_wire wire cap.2.2.2.2.2.1)
    ((List.prefix_append _ _).trans found)

end TlsAuthentication.Foundations.Authority.Stream
