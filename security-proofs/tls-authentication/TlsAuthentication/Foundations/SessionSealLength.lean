module

public import TlsAuthentication.Foundations.SessionSealBatch
import all TlsAuthentication.Foundations.GeneratorProbe
import all TlsAuthentication.Foundations.Channel
import all tls.Records.Protection
import all tls.Records.ProtectionTheorems
import all tls.Wire
import all tls.KeySchedule
import all Chacha

/-! # The complete integrity transcript fits in the projected register range -/

namespace TlsAuthentication.Foundations.Origins.SessionCut.Batch
open Targets Circuit Spec.TlsConn Spec.Tlsext Spec.Tls13 Spec.Tlsrecord Oracle Channel SessionBridge

variable {s : Suite} {key iv : Bytes} {n : Nat} {parts : List Bytes} {sent : Ledger}

private theorem encryption_length {nonce header data ct : Bytes} (offer : Offered s)
    (h : aeadEncrypt s.aead key nonce header data = some ct) :
    ct.length = data.length + 16 := by
  have kind : s.aead = .aes128Gcm ∨ s.aead = .aes256Gcm ∨ s.aead = .chacha20Poly1305 := by
    rcases offer with rfl | rfl | rfl <;> decide +kernel
  unfold aeadEncrypt at h
  cases hn : Codec.decodeExact (α := Vector UInt8 12) nonce with
  | none => rcases kind with k|k|k <;> simp [k,hn] at h
  | some v =>
    rcases kind with k|k|k <;> simp only [k,hn,Option.map_eq_some_iff] at h
    · obtain ⟨x,_,rfl⟩ := h
      exact Spec.AesModes.aesGcmEncrypt_length (Nk := 4) x (by decide) _ _ _ _ (by decide)
    · obtain ⟨x,_,rfl⟩ := h
      exact Spec.AesModes.aesGcmEncrypt_length (Nk := 8) x (by decide) _ _ _ _ (by decide)
    · obtain ⟨x,_,rfl⟩ := h
      simp [Spec.Chacha.length_chacha20AeadEncrypt]

private theorem seal_length {body ct : Bytes} (offer : Offered s)
    (h : sealPacket s key iv n body = some ct) : ct.length ≤ 16406 := by
  unfold sealPacket at h
  split at h
  · rename_i hiv
    split at h
    · rename_i ok
      dsimp only at h
      cases eq : aeadEncrypt s.aead key (perRecordNonce iv (UInt64.ofNat n) hiv)
          (body.take 5) (body.drop 5) <;> rw [eq] at h
      · contradiction
      cases h
      rw [List.length_append,encryption_length offer eq,List.length_drop,List.length_take]
      have lim : body.length ≤ 16390 := ok.2.2
      omega
    · contradiction
  · contradiction

public theorem reply_length (offer : Offered s) (seals : SealedUsing s key iv n parts sent) :
    (replies sent).length ≤ 164064 * parts.length ∧ sent.length = parts.length := by
  induction seals with
  | nil => exact ⟨Nat.le_refl _,rfl⟩
  | @cons i body ct rest tx ok tail ih =>
    have len := seal_length offer ok
    have hdr := Generator.Probe.header_bound ct.length
    have raw := Generator.Probe.raw_length ct
    simp only [replies,List.flatMap_cons,List.length_append,List.length_cons,octets,vectorBits,
      Nat.mul_succ] at ih ⊢
    omega

end TlsAuthentication.Foundations.Origins.SessionCut.Batch
