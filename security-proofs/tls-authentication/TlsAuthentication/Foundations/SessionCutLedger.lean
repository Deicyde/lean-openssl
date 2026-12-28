module

public import TlsAuthentication.Foundations.SessionCutService
import all TlsAuthentication.Foundations.Channel
import all TlsAuthentication.Witness.ClientRecords
import all tls.Messages.Session
import all tls.Records.Keys
import all tls.Records.Protection
import all tls.Records.ProtectionTheorems
import all tls.Wire

/-!
# A changed flight has an authenticated difference at a bounded position

Each fragment of the actual service emission gives one successful seal
request in the original record game. The first unequal record must be
inside the server's ledger, since neither complete handshake can be a
plaintext prefix of the other when CertificateVerify differs.
-/
namespace TlsAuthentication.Foundations.Origins.SessionCut
open Targets Composition Experiment Spec.TlsConn Spec.Tlsrecord Spec.Tlsext Channel SessionBridge

attribute [local irreducible] Service.sealRecords protect unprotect sealPacket

/-- A chronological successful seal ledger for the integrity oracle. -/
public inductive SealedUsing (suite : Spec.Tls13.Suite) (key iv : Bytes) : Nat → List Bytes → Ledger → Prop where
  | nil {seq} : SealedUsing suite key iv seq [] []
  | cons {seq body packet rest sent}
      (success : sealPacket suite key iv seq
        (request ContentType.handshake body 0) = some packet)
      (tail : SealedUsing suite key iv (seq + 1) rest sent) :
      SealedUsing suite key iv seq (body :: rest) ((seq,packet) :: sent)

public abbrev SealedPackets (k : Secret) :=
  SealedUsing k.suite (TrafficKeys.mk k 0).key (TrafficKeys.mk k 0).iv

variable {k : Secret} {seq : Nat} {parts : List Bytes} {raw : Bytes}
  {received sent : Ledger} {b c : Wire}

public theorem sealed_packets (offer : Offered k.suite)
    (made : Service.sealRecords k seq parts = some raw) :
    ∃ sent, Framed raw sent ∧ Opens k seq sent parts.flatten ∧
      SealedPackets k seq parts sent ∧ sent.length = parts.length := by
  induction parts generalizing seq raw with
  | nil => rw [Service.sealRecords] at made; cases made; exact ⟨[],.nil,.nil,.nil,rfl⟩
  | cons x xs ih =>
    rw [Service.sealRecords] at made
    split at made
    · rename_i iv
      split at made
      · contradiction
      · rename_i small
        simp only [Option.bind_eq_bind, Option.bind_eq_some_iff] at made
        obtain ⟨packet,h,more,rest,eq⟩ := made
        cases eq
        let p : TLSInnerPlaintext := ⟨x,ContentType.handshake,0⟩
        have opened := ((protect_eq_some_iff k.suite _ _ iv (UInt64.ofNat seq) packet p).mp h).1
        obtain ⟨sent,frame,ok,seals,len⟩ := ih rest
        have next := Opens.record (k := k) (seq := seq) (inner := p)
          (Nat.lt_of_not_ge small) iv opened (.inl rfl) ok
        refine ⟨_,.record seq packet frame,?_,
          .cons (protect_packet offer (Nat.lt_of_not_ge small) h) seals,by rw [List.length_cons,len]; rfl⟩
        simpa only [p, ↓reduceIte, List.flatten_cons] using next
    · contradiction

/-- Scan in order without the key, retaining the original sequence number. -/
@[expose] public def firstDifference : Ledger → Ledger → Option (Nat × Bytes)
  | [], _ => none
  | p :: _, [] => some p
  | p :: ps, q :: qs => if p = q then firstDifference ps qs else some p

private theorem skip (pre : Ledger) (a b : Ledger) :
    firstDifference (pre ++ a) (pre ++ b) = firstDifference a b := by
  induction pre with
  | nil => rfl
  | cons p pre ih =>
    rw [List.cons_append,List.cons_append,firstDifference,ite_eq_left rfl,ih]

private theorem replay_prefix {xs ys : Bytes} (client : Opens k seq received xs)
    (service : Opens k seq sent ys) (sub : received <+: sent) : xs <+: ys := by
  rcases first_opening client service with front | ⟨pre,rest,ct,cut,_,fresh,_⟩
  · exact front
  · apply False.elim
    exact fresh (sub.mem (by rw [cut]; exact List.mem_append_right _ List.mem_cons_self))

/-- The index is bounded by the number of actual service seals, even
when the incoming stream also includes alerts or compatibility records. -/
public theorem bounded_difference (same : CommonMessages b c)
    (different : b.signature.toHandshake ≠ c.signature.toHandshake)
    (client : Opens k 0 received b.encryptedFlight) (service : Opens k 0 sent c.encryptedFlight) :
    ∃ (n : Nat) (packet : Bytes),
      firstDifference received sent = some (n,packet) ∧ n < sent.length ∧ (n,packet) ∉ sent ∧
      authenticated k.suite (TrafficKeys.mk k 0).key (TrafficKeys.mk k 0).iv n packet := by
  have bad := (first_opening client service).resolve_left (fun f => different (same_signature same f))
  obtain ⟨pre,rest,packet,cut,⟨tail,rfl⟩,fresh,auth⟩ := bad
  simp only [Nat.zero_add] at cut fresh auth
  refine ⟨pre.length,packet,?_,?_,fresh,auth⟩
  · rw [cut,skip]
    cases tail with
    | nil => rfl
    | cons q qs =>
      have ne : (pre.length,packet) ≠ q := fun eq =>
        fresh (List.mem_append_right _ (List.mem_cons.mpr (.inl eq)))
      rw [firstDifference,ite_eq_right ne]
  · cases tail with
    | cons q qs => rw [List.length_append,List.length_cons]; omega
    | nil =>
      have rev : CommonMessages c b := ⟨same.first.symm,same.retry.symm,same.server.symm,
        same.extensions.symm,same.request.symm,same.certificate.symm⟩
      have sub : pre ++ [] <+: received := by rw [List.append_nil,cut]; exact List.prefix_append _ _
      exact (different (same_signature rev (replay_prefix service client sub)).symm).elim

end TlsAuthentication.Foundations.Origins.SessionCut
