module

public import TlsAuthentication.Foundations.SessionGeneral
import all TlsAuthentication.Foundations.SessionGeneralClient
import all TlsAuthentication.CertificateEvent
import all TlsAuthentication.Foundations.CaptureWire
import all TlsAuthentication.Foundations.SignatureTag
import all TlsAuthentication.Handshake
import all tls.Messages.ClientHello
import all tls.Messages.Session
import all tls.Messages.KeyExchange
import all tls.Messages.HelloChecks
import all tls.Messages.Extensions
import all tls.ClientComp
import all tls.KeySchedule
import all tls.Wire
import all tls.WireTheorems
import all tls.Wire.Presentation
import all tls.Wire.PresentationTheorems

/-!
# Comparing the two parsers on the service's ServerHello

Decode the length-delimited extension vector using the client's
fieldwise checks. A successful parse preserves exactly the sequence
of extensions in the server's encoded message.
-/

namespace TlsAuthentication.Foundations.Origins
open Targets Experiment Composition Spec.TlsConn Spec.TlsClient Spec.Tlsext Spec.Tlsext.Presentation
open Recorder

variable {Ω S A : Type} {g : Game Ω S A} {plan : ServicePlan S} {a : A}
  {ω : Ω} {v : Observation} {last : State} {r : Recorder} {t u : Trace} {b c : Wire}
  {peer : ServerSend} {w : Flight} {op : Signing} {cfg : Config}
  {hello : Hello} {s : Session} {sh : ServerHello}

private theorem parse_block {sent seen : List ExtensionType} {kind : ExtensionMessage}
    {fuel : Nat} {xs ys : List Extension}
    (read : readExtensions.go sent kind fuel seen (xs.flatMap Codec.encode) = .ok ys) :
    ys = xs := by
  induction xs generalizing fuel seen ys with
  | nil =>
    simp [readExtensions.go] at read
    cases read; rfl
  | cons x xs ih =>
    have nonempty : Codec.encode x ++ xs.flatMap Codec.encode ≠ [] := by
      change (_ :: _ :: _) ≠ []
      simp
    rw [List.flatMap_cons] at read
    cases fuel with
    | zero =>
      generalize Codec.encode x ++ xs.flatMap Codec.encode = bs at read nonempty
      cases bs <;> contradiction
    | succ n =>
      rw [readExtensions.go] at read
      obtain ⟨_,d,read⟩ := bind_ok read
      rw [field] at d
      cases d
      dsimp only at read
      split at read
      · cases read
      obtain ⟨_,tail,read⟩ := bind_ok read
      cases read
      rw [ih tail]
      exact nonempty

private theorem extension_block (sh : ServerHello) :
    ((·.items) <$> decodeWhole opaque<0..2^16-1> (Codec.encode sh.extensions)) =
      Except.ok sh.extensions.contents := by
  let block : opaque<0..2^16-1> :=
    opaqueOf sh.extensions.contents ⟨Nat.zero_le _,sh.extensions.le_ceiling⟩
  have enc : Codec.encode sh.extensions = Codec.encode block := by
    have eq : block.contents = sh.extensions.contents := List.flatMap_singleton' _
    let out (bs : Bytes) :=
      let n := lengthFieldWidth (2^16-1)
      Spec.Endian.beFixedBytes n
        ⟨bs.length % UInt8.size ^ n,Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ ++ bs
    exact congrArg out eq.symm
  rw [enc,decodeWhole,(LawfulCodec.decodeExact_eq_some_iff _ block).mpr rfl]
  rfl

private theorem extension_read {fields : HelloFields}
    (ok : readHello hello (Codec.encode sh) = .ok fields) :
    fields.extensions = sh.extensions.items := by
  change readHello hello (Codec.encode sh.legacy_version ++
    (Codec.encode sh.random ++ (Codec.encode sh.legacy_session_id_echo ++
    (Codec.encode sh.cipher_suite ++ (Codec.encode sh.legacy_compression_method ++
       Codec.encode sh.extensions))))) = .ok fields at ok
  unfold readHello at ok
  obtain ⟨_,v,ok⟩ := bind_ok ok
  rw [field] at v
  cases v
  obtain ⟨_,p,ok⟩ := bind_ok ok
  rw [field] at p
  cases p
  obtain ⟨_,_,ok⟩ := bind_ok ok
  obtain ⟨_,sid,ok⟩ := bind_ok ok
  let wide : Vec UInt8 0 (2^8-1) := ⟨sh.legacy_session_id_echo.items,
    sh.legacy_session_id_echo.floor_le,
    Nat.le_trans sh.legacy_session_id_echo.le_ceiling (by decide)⟩
  have enc : Codec.encode sh.legacy_session_id_echo = Codec.encode wide := by
    let bs := sh.legacy_session_id_echo.contents
    let out (n : Nat) := Spec.Endian.beFixedBytes n
      ⟨bs.length % UInt8.size ^ n,Nat.mod_lt _ (Nat.pow_pos (by decide))⟩ ++ bs
    exact congrArg out (show lengthFieldWidth 32 = lengthFieldWidth (2^8-1) by decide +kernel)
  rw [enc,field wide] at sid
  cases sid
  obtain ⟨_,_,ok⟩ := bind_ok ok
  obtain ⟨_,code,ok⟩ := bind_ok ok
  erw [field sh.cipher_suite] at code
  cases code
  obtain ⟨_,cmp,ok⟩ := bind_ok ok
  erw [field sh.legacy_compression_method] at cmp
  cases cmp
  dsimp only at ok
  have ne : (Codec.encode sh.extensions).isEmpty = false := by
    have len := sh.extensions.floor_le
    have notnil : Codec.encode sh.extensions ≠ [] := by
      intro nil
      change _ ++ sh.extensions.contents = [] at nil
      have zero := congrArg List.length (List.append_eq_nil_iff.mp nil).2
      change 6 ≤ sh.extensions.contents.length at len
      simp only [List.length_nil] at zero
      omega
    cases h : Codec.encode sh.extensions with
    | nil => contradiction
    | cons _ _ => rfl
  simp only [ne,Bool.false_and,Bool.false_eq_true,↓reduceIte] at ok
  obtain ⟨block,got,ok⟩ := bind_ok ok
  rw [extension_block] at got
  cases got
  obtain ⟨_,parsed,ok⟩ := bind_ok ok
  cases ok
  exact parse_block parsed

local instance : LawfulCodec KeyShareEntry :=
  LawfulCodec.ofFields (β := KeyShareEntry) (fun e => (e.group,e.key_exchange))
    (fun p => ⟨p.1,p.2⟩) (fun _ => rfl) (fun _ => rfl)

private theorem share_eq {ch : ClientHello} {retry : Option ServerHello} {entry : KeyShareEntry}
    (ok : readServerShare ch retry (extensionData sh.extensions.items ExtensionType.key_share) =
      .ok entry) : serverShare sh = some entry := by
  unfold readServerShare at ok
  split at ok
  case' h_2 => cases ok
  rename_i bs he
  obtain ⟨⟨group,rest⟩,read,ok⟩ := bind_ok ok
  obtain ⟨_,_,ok⟩ := bind_ok ok
  obtain ⟨key,whole,ok⟩ := bind_ok ok
  obtain ⟨_,_,ok⟩ := bind_ok ok
  cases ok
  unfold decodeField at read
  cases hx : decode (α := NamedGroup) bs with
  | none => rw [hx] at read; cases read
  | some p =>
    rw [hx] at read
    cases read
    have eq := (LawfulCodec.decode_eq_some_iff _ _ _).mp hx
    unfold decodeWhole at whole
    cases hy : Codec.decodeExact (α := opaque<1..2^16-1>) rest with
    | none => rw [hy] at whole; cases whole
    | some q =>
      rw [hy] at whole
      cases whole
      rw [serverShare,he,Option.bind_some]
      apply (LawfulCodec.decodeExact_eq_some_iff _ _).mpr
      change Codec.encode group ++ Codec.encode _ = _
      rw [(LawfulCodec.decodeExact_eq_some_iff _ _).mp hy]
      exact eq

private theorem checked_share {ch : ClientHello} {retry : Option ServerHello}
    {entry : KeyShareEntry} {boundary : Bool} {f : HelloFields}
    (ok : checkServerHello ch retry boundary f = .ok entry)
    (fields : f.extensions = sh.extensions.items) : serverShare sh = some entry := by
  unfold checkServerHello at ok
  dsimp only at ok
  split at ok
  all_goals
    iterate 7 obtain ⟨_,_,ok⟩ := bind_ok ok
    apply share_eq (ch := ch) (retry := retry)
    rw [← fields]
    cases h : readServerShare ch retry (extensionData f.extensions ExtensionType.key_share) <;>
      rw [h] at ok <;> cases ok
    rfl

public theorem read_share {m : Incoming}
    (ok : Runs (readServerHello hello m) t s u) (encoded : m.body.items = Codec.encode sh) :
    ∃ entry client key, serverShare sh = some entry ∧
      hello.keys.find? (·.1.group == entry.group) = some (client,key) ∧
      PrivateKey.sharedSecret key entry.key_exchange.items = some s.sharedSecret := by
  unfold readServerHello at ok
  obtain ⟨fields, _, hf, ok⟩ := Runs.bind_iff.mp ok
  obtain ⟨read, rfl⟩ := Runs.lift_iff.mp hf
  rw [encoded] at read
  have fieldsEq := extension_read read
  dsimp only at ok
  split at ok
  · obtain ⟨_, _, _, ok⟩ := Runs.bind_iff.mp ok
    cases ok
  split at ok
  case' h_2 =>
    obtain ⟨_, _, hshare, _⟩ := Runs.bind_iff.mp ok
    cases hshare
  rename_i entry check
  have recorded := checked_share check fieldsEq
  obtain ⟨_, _, hshare, ok⟩ := Runs.bind_iff.mp ok
  obtain ⟨rfl, rfl⟩ := Runs.pure_iff.mp hshare
  obtain ⟨⟨suite, _⟩, _, hneg, ok⟩ := Runs.bind_iff.mp ok
  obtain ⟨neg, rfl⟩ := Runs.lift_iff.mp hneg
  split at ok
  case' h_2 => cases ok
  obtain ⟨rfl, _⟩ := Runs.pure_iff.mp ok
  unfold negotiateShare at neg
  split at neg
  case' h_2 => cases neg
  split at neg
  case' h_2 => cases neg
  rename_i client key chosen
  split at neg <;> cases neg
  exact ⟨_,client,key,recorded,chosen,by assumption⟩

end TlsAuthentication.Foundations.Origins
