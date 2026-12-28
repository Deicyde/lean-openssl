module

public import TlsAuthentication.Foundations.RecordOpening
public import TlsAuthentication.Targets.Records
import all TlsAuthentication.Foundations.Channel
import all tls.Records.Protection
import all tls.Records.Keys
import all tls.Wire

/-!
# The first non-replayed protected record

CCS consumes no sequence number. An authenticated alert consumes one,
even though it contributes no handshake bytes. Keep both facts when
passing from the actual BIO stream to a list of authenticated packets.
-/
namespace TlsAuthentication.Foundations.Origins.SessionCut
open Targets Spec.TlsConn Spec.Tlsrecord Spec.Tlsext

public abbrev Ledger := List (Nat × Bytes)

/-- The exact raw stream with compatibility records distinguished. -/
public inductive Framed : Bytes → Ledger → Prop where
  | nil : Framed [] []
  | ccs {more log} (tail : Framed more log) :
      Framed (plain 20 ProtocolVersion.tls1_2 [1] ++ more) log
  | record {more log} (seq : Nat) (packet : Bytes) (tail : Framed more log) :
      Framed (packet ++ more) ((seq,packet) :: log)

/-- Decryption under the specified secret, in sequence order. -/
public inductive Opens (k : Secret) : Nat → Ledger → Bytes → Prop where
  | nil {seq} : Opens k seq [] []
  | record {seq : Nat} {packet msgs : Bytes} {inner : TLSInnerPlaintext} {log : Ledger}
      (small : seq < 2^64 - 1)
      (iv : 8 ≤ (TrafficKeys.mk k 0).iv.length)
      (opened : unprotect k.suite (TrafficKeys.mk k 0).key (TrafficKeys.mk k 0).iv
        iv (UInt64.ofNat seq) packet = .ok inner)
      (allowed : inner.type = ContentType.handshake ∨ inner.type = ContentType.alert)
      (tail : Opens k (seq+1) log msgs) :
      Opens k seq ((seq,packet) :: log)
        ((if inner.type = ContentType.handshake then inner.content else []) ++ msgs)

variable {k : Secret} {seq : Nat} {raw xs ys : Bytes} {received sent : Ledger}

public theorem packets (h : ProtectedRecords k seq raw xs) :
    ∃ log, Framed raw log ∧ Opens k seq log xs := by
  induction h with
  | nil => exact ⟨[],.nil,.nil⟩
  | ccs _ ih =>
    obtain ⟨log,fr,op⟩ := ih
    exact ⟨log,.ccs fr,op⟩
  | record small iv ok kind _ ih =>
    obtain ⟨log,fr,op⟩ := ih
    exact ⟨_,.record _ _ fr,.record small iv ok kind op⟩

private theorem Opens.lower (h : Opens k seq sent ys) {n : Nat} {packet : Bytes}
    (mem : (n,packet) ∈ sent) : seq ≤ n := by
  induction h with
  | nil => cases mem
  | record _ _ _ _ _ ih =>
    rcases List.mem_cons.mp mem with eq | later
    · exact Nat.le_of_eq (congrArg Prod.fst eq.symm)
    · exact Nat.le_of_succ_le (ih later)

/-- The opening is fresh under the very key, IV and sequence number of
the record game. All earlier encrypted packets are exact replays. -/
@[expose] public def FreshPacket (k : Secret) (seq : Nat) (received sent : Ledger) : Prop :=
  ∃ (pre rest : Ledger) (packet : Bytes),
    received = pre ++ (seq + pre.length, packet) :: rest ∧ pre <+: sent ∧
    (seq + pre.length,packet) ∉ sent ∧
    Channel.authenticated k.suite (TrafficKeys.mk k 0).key (TrafficKeys.mk k 0).iv
      (seq + pre.length) packet

/-- Either the accepted plaintext is a prefix, or a first non-replayed
authenticated opening exists. There is no alignment hypothesis on
fragment boundaries, the number of encrypted packets or CCS positions. -/
public theorem first_opening (client : Opens k seq received xs) (server : Opens k seq sent ys) :
    xs <+: ys ∨ FreshPacket k seq received sent := by
  induction client generalizing sent ys with
  | nil => exact .inl ⟨ys,rfl⟩
  | @record seq packet msgs inner log small iv ok kind later ih =>
    have auth := Channel.authenticated_of_unprotect (hiv := iv) small ok
    by_cases mem : (seq,packet) ∈ sent
    · cases server with
      | nil => cases mem
      | @record _ packet' msgs' inner' log' _ _ ok' _ serverTail =>
        have eq := (List.mem_cons.mp mem).resolve_right (fun h =>
          (Nat.not_succ_le_self _) (serverTail.lower h))
        have same : packet = packet' := congrArg Prod.snd eq
        subst packet'
        have plain : inner = inner' := Except.ok.inj (ok.symm.trans ok')
        subst inner'
        rcases ih serverTail with ⟨rest,rfl⟩ | ⟨pre,rest,ct,cut,front,fresh,verified⟩
        · exact .inl ⟨rest,List.append_assoc _ _ _⟩
        · right
          refine ⟨(seq,packet) :: pre,rest,ct,?_,?_,?_,?_⟩
          · rw [cut,List.cons_append,List.length_cons,
              show seq + (pre.length + 1) = seq + 1 + pre.length by omega]
          · obtain ⟨more,eq⟩ := front
            exact ⟨more, by rw [List.cons_append,eq]⟩
          · intro bad
            rcases List.mem_cons.mp bad with eq | mem
            · have h := congrArg Prod.fst eq
              change seq + (pre.length + 1) = seq at h
              omega
            · rw [List.length_cons,show seq + (pre.length + 1) = seq + 1 + pre.length by omega] at mem
              exact fresh mem
          · rw [List.length_cons,show seq + (pre.length + 1) = seq + 1 + pre.length by omega]
            exact verified
    · exact .inr ⟨[],log,packet,rfl,⟨sent,rfl⟩,mem,auth⟩

end TlsAuthentication.Foundations.Origins.SessionCut
