module

public import TlsAuthentication.Foundations.SessionBridgeSwap
public import TlsAuthentication.Foundations.RecordOpening
import all TlsAuthentication.Foundations.RecordOpening
import all TlsAuthentication.Foundations.Channel
import all tls.Records.Protection
import all tls.Wire
import all tls.KeySchedule
import all tls.Wire.Presentation

/-!
# Original TLS record protection and the two record games

The seal request is assembled from the content, type and amount of
padding before encryption. The header is the same one used by protect
for every suite in the client offer. Opening uses the exact packet and
sequence number, with the original send ledger consulted under that nonce.
-/

namespace TlsAuthentication.Foundations.Origins.SessionBridge
open Targets Composition Oracle Channel Spec.Tls13 Spec.Tlsrecord Spec.Tlsext

variable {s : Suite} {key iv body ct : Bytes} {typ : ContentType} {padding n : Nat}

@[expose] public def inner (typ : ContentType) (body : Bytes) (padding : Nat) : Bytes :=
  body ++ [typ] ++ List.replicate padding 0

@[expose] public def header (size : Nat) : Header :=
  ⟨ContentType.application_data, ProtocolVersion.tls1_2, UInt16.ofNat (size + 16)⟩

/-- The five associated-data bytes and the exact TLSInnerPlaintext. -/
@[expose] public def request (typ : ContentType) (body : Bytes) (padding : Nat) : Bytes :=
  let data := inner typ body padding
  Codec.encode (header data.length) ++ data

private theorem request_fields (typ : ContentType) (body : Bytes) (pad : Nat) :
    let data := inner typ body pad
    (request typ body pad).length = 5 + data.length ∧
    (request typ body pad).take 5 = Codec.encode (header data.length) ∧
    (request typ body pad).drop 5 = data := by
  unfold request
  dsimp only
  rw [List.length_append, Channel.header_width, List.take_left' (Channel.header_width _),
    List.drop_left' (Channel.header_width _)]
  exact ⟨rfl, rfl, rfl⟩

public theorem requests_compatible {m : Move} {typ' : ContentType} {body' : Bytes} {pad' : Nat}
    (left : m.left = request typ body padding) (right : m.right = request typ' body' pad')
    (sizes : body.length + padding = body'.length + pad') : Compatible m := by
  have same : (inner typ body padding).length = (inner typ' body' pad').length := by
    simp only [inner, List.length_append, List.length_cons, List.length_nil, List.length_replicate]
    omega
  obtain ⟨a, b, _⟩ := request_fields typ body padding
  obtain ⟨c, d, _⟩ := request_fields typ' body' pad'
  unfold Compatible
  rw [left, right, a, b, c, d, same]
  exact ⟨rfl, rfl⟩

private theorem sixteen (offer : Offered s) : tagLength s.aead = 16 := by
  rcases offer with rfl | rfl | rfl <;> rfl

/-- Every successful call to the pinned TLS sender has the same
ciphertext as the bounded seal oracle on this pre-encryption request. -/
public theorem protect_packet {h : 8 ≤ iv.length} (offer : Offered s)
    (small : n < 2^64 - 1)
    (made : protect s key iv h (UInt64.ofNat n) typ body padding = some ct) :
    sealPacket s key iv n (request typ body padding) = some ct := by
  unfold protect at made
  split at made
  · contradiction
  split at made
  · contradiction
  split at made
  · contradiction
  split at made
  · contradiction
  rename_i bounded
  split at made
  · contradiction
  have len : (inner typ body padding).length ≤ maxPlaintextLength + 1 := by
    simp only [inner, List.length_append, List.length_cons, List.length_nil, List.length_replicate]
    omega
  obtain ⟨size, head, data⟩ := request_fields typ body padding
  have ok : n < 2^64 - 1 ∧ 5 ≤ (request typ body padding).length ∧
      (request typ body padding).length ≤ 5 + maxPlaintextLength + 1 := by omega
  unfold sealRecord at made
  rw [sixteen offer] at made
  dsimp only at made
  split at made
  · contradiction
  unfold sealPacket
  rw [dite_eq_left h, ite_eq_left ok, head, data]
  change (aeadEncrypt s.aead key (perRecordNonce iv (UInt64.ofNat n) h)
    (Codec.encode (header (inner typ body padding).length)) (inner typ body padding)).map
    (Codec.encode (header (inner typ body padding).length) ++ ·) = some ct at made
  dsimp only
  cases enc : aeadEncrypt s.aead key (perRecordNonce iv (UInt64.ofNat n) h)
      (Codec.encode (header (inner typ body padding).length)) (inner typ body padding)
    <;> rw [enc] at made <;> exact made

/-- On the real side the left-hand request reproduces the original
sender's output and sequence counter. -/
public theorem real_seal {h : 8 ≤ iv.length} (offer : Offered s)
    (st : Seals) (m : Move) (good : Compatible m) (small : st.next < 2^64 - 1)
    (packet : m.left = request typ body padding)
    (made : protect s key iv h (UInt64.ofNat st.next) typ body padding = some ct) :
    sealStep s key iv (some false) st m =
      (⟨st.next + 1, (st.next, ct) :: st.sent⟩, true :: Circuit.octets ct) := by
  have valid : (m.left.length == m.right.length && m.left.take 5 == m.right.take 5) = true := by
    rw [good.1, good.2]
    simp
  simp only [sealStep, Option.isNone_some, Bool.false_or, valid, Option.some.injEq, Bool.false_eq_true, ↓reduceIte]
  simp only [packet, protect_packet offer small made]

/-- On a compatible pair, the chosen right-hand TLS seal appears in
the adaptive game's actual reply and is logged under the old counter. -/
public theorem ideal_seal {h : 8 ≤ iv.length} (offer : Offered s)
    (st : Seals) (m : Move) (good : Compatible m) (small : st.next < 2^64 - 1)
    (packet : m.right = request typ body padding)
    (made : protect s key iv h (UInt64.ofNat st.next) typ body padding = some ct) :
    sealStep s key iv (some true) st m =
      (⟨st.next + 1, (st.next, ct) :: st.sent⟩, true :: Circuit.octets ct) := by
  simp only [sealStep, Option.isNone_some, Bool.false_or, good.1, good.2,
    beq_self_eq_true, Bool.and_self, ↓reduceIte, packet, protect_packet offer small made]

private theorem not_exhausted {seq : UInt64} {h : 8 ≤ iv.length} {plain : TLSInnerPlaintext}
    (opened : unprotect s key iv h seq ct = .ok plain) : seq.toNat < 2^64 - 1 := by
  have diff : seq ≠ lastSequenceNumber := by
    intro eq
    unfold unprotect at opened
    rw [eq] at opened
    split at opened
    · cases opened
    split at opened
    · cases opened
    split at opened
    · cases opened
    split at opened
    · cases opened
    rw [ite_eq_left rfl] at opened
    cases opened
  apply Classical.byContradiction
  intro bad
  have top : lastSequenceNumber.toNat = 2^64 - 1 := rfl
  have bound : seq.toNat < 2^64 := seq.toNat_lt
  exact diff (UInt64.toNat_inj.mp (by omega))

/-- The final output identifies an actual successful opening under a
sequence-number/packet pair absent from the ideal privacy run. -/
@[expose] public def FreshOpening (s : Suite) (p : Player) (coins : Bytes) : Prop :=
  let k := coins.take s.keyLen
  let v := coins.drop s.keyLen
  let (st, out) := run p [] (sealStep s k v (some true)) {}
  ∃ (seq : UInt64) (h : 8 ≤ v.length) (plain : TLSInnerPlaintext),
    out.index = seq.toNat ∧ (seq.toNat, out.left) ∉ st.sent ∧
      unprotect s k v h seq out.left = .ok plain

/-- A fresh TLS opening in the ideal privacy run supplies the original
integrity-game event with the same charged queries and final packet. -/
public theorem record_event {p : Player} {coins : Bytes}
    (good : WellPaired s p coins) (opened : FreshOpening s p coins) :
    recordForgery s (integrity p) coins := by
  unfold recordForgery
  dsimp only
  rw [run_eq good]
  unfold FreshOpening at opened
  dsimp only at opened
  obtain ⟨seq, h, plain, idx, fresh, ok⟩ := opened
  rw [idx]
  exact ⟨fresh, authenticated_of_unprotect (plain := plain) (hiv := h)
    (not_exhausted ok) (by rw [UInt64.ofNat_toNat]; exact ok)⟩

end TlsAuthentication.Foundations.Origins.SessionBridge
