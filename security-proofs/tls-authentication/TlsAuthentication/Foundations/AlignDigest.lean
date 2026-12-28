module

public import TlsAuthentication.Foundations.TranscriptBound
import all TlsAuthentication.Foundations.OriginsWire
import all TlsAuthentication.Foundations.CaptureBinding
import all TlsAuthentication.Foundations.Channel
import all tls.ClientComp
import all tls.Messages.Session
import all tls.Messages.KeyExchange
import all tls.Messages.HelloChecks
import all tls.KeySchedule
import all tls.Wire

/-!
# Which transcript digests are used by an accepting client and its signer?

A `Signed` history fragment alone does not constrain the suite of an
arbitrary session. We recover it from the actual service transition and
recover the client's hash independently from a successful negotiation.
-/

namespace TlsAuthentication.Foundations.Origins
open Targets Experiment Composition Spec.TlsConn Spec.TlsClient Spec.Tlsext Spec.Tls13

variable {Ω S A : Type} {g : Game Ω S A} {plan : ServicePlan S} {srv : Server S}
  {s : S} {h : History} {id : Nat} {peer : ServerSend} {b : Wire}

private theorem suite_step {i : Nat} {packet reply : Bytes} {next : S}
    (step : plan.Step srv s i packet next reply h) (member : Entry.finish id peer ∈ h) :
    Channel.Offered peer.beforeFinished.suite := by
  unfold ServicePlan.Step at step
  split at step
  · obtain ⟨_,_,_,_,_,action⟩ := step
    split at action
    · rw [action.2.1] at member; contradiction
    · rw [action.2.1] at member; contradiction
    · rw [action.2.2.1] at member; contradiction
    obtain ⟨_,_,_,_,_,_,exchange⟩ := action
    split at exchange
    · rw [exchange.2] at member; contradiction
    split at exchange
    · rw [exchange.2] at member; contradiction
    obtain ⟨_,negotiated,signed⟩ := exchange
    dsimp only at signed
    split at signed
    · rw [signed.2] at member; contradiction
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,log⟩ := signed
    rw [log] at member
    simp at member
    obtain ⟨rfl,rfl⟩ := member
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,suite⟩ := negotiated
    exact suite
  · rw [step.2.2] at member; contradiction

private theorem suite_script (honest : HonestServer g plan) (program : Script) (s : S)
    (log : List (Call × Result))
    (member : Entry.finish id peer ∈ history g.server program s log) :
    Channel.Offered peer.beforeFinished.suite := by
  induction program generalizing s log with
  | stop => rw [history] at member; contradiction
  | client cmd next ih =>
    cases log with
    | nil => rw [history] at member; contradiction
    | cons pair tail =>
      obtain ⟨call,r⟩ := pair
      rw [history] at member
      split at member
      · contradiction
      split at member
      · simp at member
      · exact ih r s tail (by simpa using member)
  | corrupt key next ih =>
    rw [history] at member
    exact ih ((g.server.credential s key).getD []) s log (by simpa using member)
  | server i packet next ih =>
    obtain ⟨s',reply,entries,received⟩ :
        ∃ s' reply entries, g.server.receive s i packet = (s',reply,entries) :=
      ⟨_,_,_,rfl⟩
    rw [history,received] at member
    simp only [List.mem_append,List.mem_singleton,reduceCtorEq,false_or,or_false] at member
    have step := honest.transition _ _ _ _ _ _ received
    rcases member with here | later
    · exact suite_step step here
    · exact ih reply s' log later

/-- Every completed slot uses a service suite from the protocol's list. -/
public theorem issued_suite (honest : HonestServer g plan) (a : A) (ω : Ω) (v : Observation)
    (issued : Issued (g.log a ω v) id peer b) : Channel.Offered peer.beforeFinished.suite :=
  suite_script honest (g.script a ω) (g.initial ω) v.log (finish_mem issued)

@[expose] public def KnownDigest (suite : Suite) : Prop :=
  suite.hash = aes128GcmSha256.hash ∨ suite.hash = aes256GcmSha384.hash

private theorem selected_digest {suite : Suite} {code : CipherSuite}
    (eq : cipherSuiteOf? code = some suite) : KnownDigest suite := by
  unfold cipherSuiteOf? at eq
  split at eq <;> cases eq <;> first | exact .inl rfl | exact .inr rfl

private theorem negotiated_digest {cfg : Config} {t u : Trace} {before : Session}
    (valid : b.Valid) (h : b.Negotiated cfg t before u) : KnownDigest before.suite := by
  obtain ⟨offer, initial, offered, run, _, request⟩ := h
  have eq : before.suite = initial.suite := by
    split at request
    · subst before; rfl
    · obtain ⟨_, rfl⟩ := request_recorded request
      rfl
  rw [eq]
  unfold readServerHello at run
  obtain ⟨fields, _, hf, run⟩ := Runs.bind_iff.mp run
  obtain ⟨_, rfl⟩ := Runs.lift_iff.mp hf
  dsimp only at run
  split at run
  · obtain ⟨_, _, _, run⟩ := Runs.bind_iff.mp run
    cases run
  split at run
  case' h_2 =>
    obtain ⟨_, _, hshare, _⟩ := Runs.bind_iff.mp run
    cases hshare
  obtain ⟨_, _, hshare, run⟩ := Runs.bind_iff.mp run
  obtain ⟨_, rfl⟩ := Runs.pure_iff.mp hshare
  obtain ⟨⟨suite, _⟩, _, hneg, run⟩ := Runs.bind_iff.mp run
  obtain ⟨neg, rfl⟩ := Runs.lift_iff.mp hneg
  obtain ⟨_, enc, _⟩ := Recorder.offered_bytes offered valid suite
  rw [enc] at run
  obtain ⟨rfl, _⟩ := Runs.pure_iff.mp run
  unfold negotiateShare at neg
  split at neg
  case' h_2 => cases neg
  rename_i selected
  split at neg
  case' h_2 => cases neg
  split at neg <;> cases neg
  exact selected_digest selected

public theorem captured_digest {addr : Vector UInt8 4} {r : Recorder} {x : Sample}
    {v : Observation} {last : State} {t : Trace} {w : Flight}
    (cap : Captured r addr x v last t b w) : KnownDigest w.before.suite := by
  obtain ⟨_, _, _, _, wire, run, body, _⟩ := cap
  obtain ⟨_, _, _, _, _, _, _, _, _, _, ⟨_, neg⟩, _⟩ := body
  exact negotiated_digest (Recorder.valid_wire wire run) neg

private theorem service_digest {suite : Suite} (h : Channel.Offered suite) :
    KnownDigest suite := by
  rcases h with rfl | rfl | rfl
  · exact .inl rfl
  · exact .inr rfl
  · exact .inl rfl

public theorem digest_congr {s t : Suite} (h : s.hash = t.hash) (bs : Bytes) :
    transcriptHash s bs = transcriptHash t bs :=
  congrArg (fun hash => (hash.hash bs).toList) h

/-- The signed inputs may refer to distinct AEAD suites. Their digest widths
nevertheless identify the same SHA-2 variant in the two original computations. -/
public theorem common_digest {client server : Suite} {left right : Bytes}
    (ch : KnownDigest client) (sh : Channel.Offered server)
    (equal : transcriptHash client left = transcriptHash server right) :
    ∃ suite ∈ [aes128GcmSha256, aes256GcmSha384],
      client.hash = suite.hash ∧ server.hash = suite.hash ∧
      transcriptHash suite left = transcriptHash suite right := by
  have size := congrArg List.length equal
  simp only [transcriptHash, Vector.length_toList] at size
  rcases ch with a | a <;> rcases service_digest sh with b | b
  · refine ⟨aes128GcmSha256, List.mem_cons_self, a, b, ?_⟩
    exact (digest_congr a left).symm.trans (equal.trans (digest_congr b right))
  · rw [a, b] at size
    exact False.elim ((by decide : 32 ≠ (48 : Nat)) size)
  · rw [a, b] at size
    exact False.elim ((by decide : 48 ≠ (32 : Nat)) size)
  · refine ⟨aes256GcmSha384, List.mem_cons_of_mem _ List.mem_cons_self, a, b, ?_⟩
    exact (digest_congr a left).symm.trans (equal.trans (digest_congr b right))

end TlsAuthentication.Foundations.Origins
