module

public import TlsAuthentication.Foundations.SessionSealSchedule
public import TlsAuthentication.Foundations.SessionBridgeFinish
import all TlsAuthentication.Foundations.SessionBridgePacket
import all TlsAuthentication.Foundations.Channel
import all TlsAuthentication.Foundations.Service
import all TlsAuthentication.Foundations.CopyMove
import all TlsAuthentication.Targets.Transcript
import all tls.Wire.Presentation
import all tls.Wire
import all tls.ClientComp
import all tls.Messages.Session
import all tls.Records.Output
import all tls.Records.Protection
import all tls.KeySchedule

/-!
# Computing the reference service's plaintext before requesting seals

The inputs are the selected draft, public hello, retry state and signature
bytes. The transcript, including the synthetic message_hash on retry, is
derived here. The Finished key is a separate argument. No traffic key,
IV, ciphertext, shared secret or complete service session is needed.
-/

namespace TlsAuthentication.Foundations.Origins.SessionCut.Batch
open Targets Composition Experiment Spec.TlsConn Spec.TlsClient Spec.Tlsext Spec.Tls13
open Spec.Tlsext.Presentation Service Channel Oracle SessionBridge

public structure Source where
  retry : Option (Handshake × Incoming)
  draft : Draft
  hello : Incoming
  output : Bytes

variable {s : Suite} {src : Source} {slot : Slot} {d : Draft} {hello sig fin : Incoming}
  {output key : Bytes} {cv : CertificateVerify}

@[expose] public def prepare (slot : Slot) (d : Draft) (hello : Incoming)
    (output : Bytes) : Source :=
  ⟨slot.retry,d,hello,output⟩

@[expose] public def Source.hellos (src : Source) (s : Suite) : Bytes :=
  let initial := match src.retry with
    | none => Wire.bytes src.draft.offer
    | some (one,retry) =>
      Wire.frame 254 (transcriptHash s (Wire.bytes one)) ++
        Wire.bytes retry.toHandshake ++ Wire.bytes src.draft.offer
  initial ++ Wire.bytes src.hello.toHandshake

@[expose] public def Source.certificateVerify (src : Source) : Bytes :=
  if ok : src.output.length < 2^16 then
    let cv : CertificateVerify := ⟨src.draft.algorithm,
      opaqueOf src.output ⟨Nat.zero_le _,by omega⟩⟩
    Wire.frame HandshakeType.certificate_verify (Codec.encode cv)
  else []

@[expose] public def Source.headers (src : Source) : List Bytes :=
  [Wire.bytes src.draft.extensions.toHandshake] ++
    src.draft.request.toList.map (fun m => Wire.bytes m.toHandshake) ++
    [Wire.bytes src.draft.certificate.toHandshake,src.certificateVerify]

@[expose] public def Source.transcript (src : Source) (s : Suite) : Bytes :=
  src.hellos s ++ src.headers.flatten

@[expose] public def Source.finished (src : Source) (s : Suite) (key : Bytes) : Bytes :=
  Wire.frame HandshakeType.finished
    (Spec.Hmac.hmac s.hash key (transcriptHash s (src.transcript s))).toList

@[expose] public def Source.fragments (src : Source) (s : Suite) (key : Bytes) : List Bytes :=
  (src.headers ++ [src.finished s key]).flatMap Spec.TlsConn.fragments

/-- A literal player description must obey the budget even on unused
inputs. The bound is inactive on every issued flight, for every choice
of Finished key. -/
@[expose] public def Source.parts (src : Source) (s : Suite) (key : Bytes) : List Bytes :=
  (src.fragments s key).take maxSeals

public theorem Source.limit (src : Source) (s : Suite) (key : Bytes) :
    (src.parts s key).length ≤ maxSeals := by
  rw [parts,List.length_take]
  exact Nat.min_le_left _ _

public theorem Source.fragment_count (src : Source) (s : Suite) (key : Bytes) :
    (src.fragments s key).length = (src.headers.flatMap Spec.TlsConn.fragments).length + 1 := by
  have size : (src.finished s key).length = 4 + s.hash.L := by
    rw [finished,Wire.frame,List.length_append,Vector.length_toList]
    rfl
  have cap : s.hash.L < 256 := s.hashLen_lt
  rw [fragments,List.flatMap_append,List.flatMap_singleton,List.length_append]
  unfold Spec.TlsConn.fragments
  rw [List.length_map,List.length_range,size]
  unfold Spec.Tlsrecord.maxPlaintextLength
  omega

public theorem prepare_hellos (slot : Slot) (d : Draft) (hello sig fin : Incoming)
    (output : Bytes) (s : Suite) :
    (prepare slot d hello output).hellos s = (flight slot d hello sig fin).helloBytes s := by
  simp only [prepare,Source.hellos,flight,Wire.helloBytes]
  cases slot.retry <;> rfl

public theorem prepare_signature
    (small : output.length < 2^16)
    (same : cv.signature.items = output) (alg : cv.algorithm = d.algorithm)
    (encoded : Codec.encode cv = sig.body.items)
    (tag : sig.msg_type = HandshakeType.certificate_verify) :
    (prepare slot d hello output).certificateVerify = Wire.bytes sig.toHandshake := by
  change _ = Wire.frame sig.msg_type sig.body.items
  rw [tag,← encoded]
  subst output
  simp only [prepare,Source.certificateVerify,dite_eq_left small,← alg]
  rfl

public theorem prepare_headers
    (small : output.length < 2^16)
    (same : cv.signature.items = output) (alg : cv.algorithm = d.algorithm)
    (encoded : Codec.encode cv = sig.body.items)
    (tag : sig.msg_type = HandshakeType.certificate_verify) :
    (prepare slot d hello output).headers =
      (messages (flight slot d hello sig fin)).dropLast := by
  rw [Source.headers,prepare_signature small same alg encoded tag]
  simp only [prepare,flight,messages]
  cases d.request <;> rfl

public theorem Source.literal {body : Bytes} (member : body ∈ src.parts s key)
    (past : Circuit.Bits) :
    eval (query body) past = ⟨0,0,request ContentType.handshake body 0,[]⟩ := by
  have full := List.mem_of_mem_take member
  obtain ⟨msg,_,fr⟩ := List.mem_flatMap.mp full
  unfold Spec.TlsConn.fragments at fr
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp fr
  rw [query,CopyMove.eval _ _ (by decide : 0 < 8) (by decide : 0 < 2^0)]
  unfold message
  congr 1
  apply List.take_of_length_le
  rw [(request_fields _ _ _).1]
  simp only [inner,List.length_append,List.length_replicate,List.length_cons,
    List.length_nil,List.length_take,Spec.Tlsrecord.maxPlaintextLength]
  omega

/-- For any received replies, the actual query payloads are already fixed. -/
public theorem Source.literal_queries (src : Source) (s : Suite) (key : Bytes)
    (last : Instruction) (past : Circuit.Bits) :
    ((player (src.parts s key) last).queries.map (fun u => (eval u past).left)) =
      (src.parts s key).map (fun body => request ContentType.handshake body 0) := by
  rw [player,List.map_map]
  apply List.map_inj_left.mpr
  intro body member
  simp only [Function.comp_apply,Source.literal member]

/-- Replacing just the Finished key cannot change the fragment count or
the capacity check. In particular no truncation occurs on an ideal key
if the service accepted the original flight. -/
public theorem Source.no_clipping {other : Bytes}
    (fits : (src.fragments s key).length ≤ maxSeals) :
    src.parts s other = src.fragments s other := by
  apply List.take_of_length_le
  rwa [fragment_count,← fragment_count src s key]

end TlsAuthentication.Foundations.Origins.SessionCut.Batch
