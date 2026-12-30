module

public import TlsAuthentication.Foundations.SessionCutBound
public import TlsAuthentication.Foundations.AuthGeneralOpen
public import TlsAuthentication.Foundations.Population
import all TlsAuthentication.Foundations.AuthGeneralOpen
import all tls.Records.Keys
import all tls.Records.Protection
import all tls.Wire

/-!
# A key-independent scan of the network's entire BIO feed

Only complete outer records are enumerated. An application-data header adds
an opening candidate before any tag or inner type is checked. The scanner
therefore includes both successful openings and failed candidates. Plain
handshake and compatibility records consume bytes without advancing the
protected sequence number.
-/

namespace TlsAuthentication.Foundations.Origins.SessionCut
open Targets Composition Experiment Spec.TlsConn Spec.Tlsext Spec.Tlsrecord

/-- Return the protected flag, entire packet and unread suffix.
The same five header bytes and two-byte length are used by the client. -/
@[expose] public def nextPacket : Bytes → Option (Bool × Bytes × Bytes)
  | kind :: a :: b :: hi :: lo :: rest =>
    let len := hi.toNat * 256 + lo.toNat
    if rest.length < len then none
    else some (kind == ContentType.application_data,
      [kind,a,b,hi,lo] ++ rest.take len, rest.drop len)
  | _ => none

/-- Fuel counts outer frames, including plaintext and CCS. -/
@[expose] public def scanPackets : Nat → Nat → Bytes → Ledger
  | 0, _, _ => []
  | fuel + 1, seq, input =>
    match nextPacket input with
    | none => []
    | some (false,_,rest) => scanPackets fuel seq rest
    | some (true,packet,rest) => (seq,packet) :: scanPackets fuel (seq+1) rest

variable {seq fuel : Nat} {raw packet rest : Bytes} {flag : Bool}

public theorem next_plain (kind : ContentType) (version : UInt16) (body more : Bytes)
    (size : body.length < 65536) :
    nextPacket (plain kind version body ++ more) =
      some (kind == ContentType.application_data, plain kind version body, more) := by
  have len : (UInt8.ofNat (body.length / 256)).toNat * 256 +
      (UInt8.ofNat body.length).toNat = body.length := by
    rw [UInt8.toNat_ofNat',UInt8.toNat_ofNat']
    omega
  have enough : ¬ body.length + more.length < body.length := by omega
  simp only [plain,List.cons_append,List.nil_append,nextPacket,len,List.take_left,
    List.drop_left,List.length_append,enough,↓reduceIte]

public theorem next_split (ok : nextPacket raw = some (flag,packet,rest)) :
    raw = packet ++ rest ∧ 5 ≤ packet.length ∧
      ∀ suffix, nextPacket (raw ++ suffix) = some (flag,packet,rest ++ suffix) := by
  unfold nextPacket at ok
  split at ok
  · rename_i kind a b hi lo more
    dsimp only at ok
    split at ok
    · contradiction
    rename_i full
    have len : hi.toNat * 256 + lo.toNat ≤ more.length := Nat.le_of_not_lt full
    cases ok
    refine ⟨?_,?_,?_⟩
    · rw [List.append_assoc,List.take_append_drop]
      rfl
    · simp only [List.length_append, List.length_cons, List.length_nil]
      omega
    · intro suffix
      have enough : ¬ more.length + suffix.length < hi.toNat * 256 + lo.toNat := by omega
      simp only [List.cons_append,nextPacket,List.length_append,enough,↓reduceIte,
        List.take_append_of_le_length len,List.drop_append_of_le_length len]
  · contradiction

public theorem scan_charge (fuel seq : Nat) (raw : Bytes) :
    5 * (scanPackets fuel seq raw).length ≤ raw.length := by
  induction fuel generalizing seq raw with
  | zero => simp [scanPackets]
  | succ fuel ih =>
    rw [scanPackets]
    cases h : nextPacket raw with
    | none => simp
    | some out =>
      obtain ⟨flag,packet,rest⟩ := out
      obtain ⟨eq,lo,_⟩ := next_split h
      rw [eq,List.length_append]
      cases flag <;> simp only [List.length_cons]
      · have := ih seq rest
        omega
      · have := ih (seq+1) rest
        omega

/-- Increasing the feed at a later adaptive call never changes an
earlier complete candidate, even for malformed input or a rejected tag. -/
public theorem scan_prefix (fuel seq : Nat) (raw extra : Bytes) :
    scanPackets fuel seq raw <+: scanPackets fuel seq (raw ++ extra) := by
  induction fuel generalizing seq raw with
  | zero => exact ⟨[],rfl⟩
  | succ fuel ih =>
    rw [scanPackets,scanPackets]
    cases h : nextPacket raw with
    | none => exact ⟨_,rfl⟩
    | some out =>
      obtain ⟨flag,packet,rest⟩ := out
      rw [(next_split h).2.2 extra]
      cases flag with
      | false => exact ih seq rest
      | true =>
        obtain ⟨suffix,eq⟩ := ih (seq+1) rest
        exact ⟨suffix,by simp only [List.cons_append,eq]⟩

end TlsAuthentication.Foundations.Origins.SessionCut
