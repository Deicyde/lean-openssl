module

public import TlsAuthentication.Acceptance
public import TlsAuthentication.Alignment
import all tls.Messages.Validation
import all tls.Messages.Session

/-!
# Remaining obligations for server authentication

A union bound separates coverage, the connection-to-handshake link, certificate policy,
signature freshness and session agreement. No term is assumed negligible here.
-/

namespace TlsAuthentication.Experiment

open Spec.TlsConn Spec.Tlsext Spec.TlsClient TlsAuthentication.Composition

/-- A checked flight with the key reported in the reference history and the secrets
installed in its end state. Existence is an obligation for the full record driver.
This relation alone does not reconstruct the execution from network bytes. -/
public structure Evidence (cfg : Config) (last : State) (w : Flight) : Prop where
  flight : ∃ t, Runs (handshake cfg) t () [] ∧ w.CheckedAt cfg (PostHello w.before t)
  reported : ReportedKey last.events w.key
  read : last.records.readKeys.map TrafficKeys.secret = some w.completed.serverApplicationSecret
  write : last.records.writeKeys.map TrafficKeys.secret = some w.completed.clientApplicationSecret

/-- Exact domain-separated bytes of the client's CertificateVerify input. -/
@[expose] public def signedBytes (w : Flight) : List UInt8 :=
  signedContent (Spec.Tls13.transcriptHash w.certified.suite w.certified.transcript)

/-- Signing history, across sessions, up to the experiment's stopping point. Its
completeness and connection to a signing oracle must be justified by a concrete game. -/
public abbrev SigningLog (Ω : Type) := Ω → Spec.Keys.PublicKey → List UInt8 → Prop

/-- The fresh-message case for an RSA leaf yields a real accepting verification equation.
A reduction to the RSA-PSS game still needs key generation, oracle and cost hypotheses. -/
public theorem rsa_new_message {Ω : Type} {log : SigningLog Ω} {ω : Ω} {cfg : Config}
    {last : State} {w : Flight} {n e : List UInt8} (h : Evidence cfg last w)
    (key : w.key = .rsa n e) (fresh : ¬ log ω w.key (signedBytes w)) :
    ∃ (cv : CertificateVerify) (d : Spec.Sha2.Variant),
      ParsedSignature w.signature cv ∧ rsaPssRsaeSchemes.lookup cv.algorithm = some d ∧
      ¬ log ω (.rsa n e) (signedBytes w) ∧
      let H := Spec.Sha2.hashFunction d
      Spec.RsaVerify.pssVerify H (Spec.Modarith.os2ip n) (Spec.Modarith.os2ip e)
        (signedBytes w) cv.signature.items H.L = true := by
  obtain ⟨_, _, checked⟩ := h.flight
  obtain ⟨cv, d, parsed, _, lookup, equation⟩ := checked.checked.rsa key
  rw [key] at fresh
  exact ⟨cv, d, parsed, lookup, fresh, equation⟩

/-- A pre-acceptance server send with the same service, credential, key agreement
inputs and transcript, with Finished computed on the server side. -/
@[expose] public def HasAlignedSend (cfg : Config) (sent : List ServerSend) (w : Flight) : Prop :=
  ∃ peer ∈ sent, peer.name = cfg.host ∧ peer.signingKey = w.key ∧
    ValidFinished peer ∧ Aligned w peer

variable {Ω : Type} {address : Vector UInt8 4}

public theorem partner_of_aligned {cfg : Config} {sent : List ServerSend} {last : State}
    {w : Flight} (policy : Policy Ω) (ω : Ω) (h : Evidence cfg last w)
    (auth : policy.authorized ω cfg.host w.key) (peer : HasAlignedSend cfg sent w) :
    ∃ p ∈ sent, Partner policy ω cfg last p := by
  obtain ⟨p, mem, name, key, valid, aligned⟩ := peer
  obtain ⟨_, _, checked⟩ := h.flight
  obtain ⟨_, read, write⟩ := aligned.agree checked.checked valid
  refine ⟨p, mem, name, key.symm ▸ auth, ?_, valid.1, valid.2, ?_⟩
  · rw [key]
    exact h.reported
  · dsimp only
    rw [read, write]
    exact ⟨h.read, h.write⟩

/-- Each term is evaluated on an actual, fresh, accepting *reference* execution. -/
@[expose] public def AtAccept (address : Vector UInt8 4) (sample : Ω → Sample)
    (policy : Policy Ω) (test : Ω → Config → State → List ServerSend → Prop) : Ω → Prop :=
  Observed (spec address) (fun ω => (sample ω).input) fun ω v =>
    policy.fresh ω ∧ ∃ sent last, v.world = some sent ∧
      ReferenceEnd address (sample ω) v last ∧ last.stage = .connected ∧
      test ω (sample ω).config last sent

@[expose] public def MissingFlight (_ : Ω) (cfg : Config) (last : State) (_ : List ServerSend) :=
  ¬ ∃ w, Evidence cfg last w

@[expose] public def Unauthorized (policy : Policy Ω) (ω : Ω) (cfg : Config)
    (last : State) (_ : List ServerSend) : Prop :=
  ∃ w, Evidence cfg last w ∧ ¬ policy.authorized ω cfg.host w.key

@[expose] public def NewMessage (policy : Policy Ω) (log : SigningLog Ω) (ω : Ω) (cfg : Config)
    (last : State) (_ : List ServerSend) : Prop :=
  ∃ w, Evidence cfg last w ∧ policy.authorized ω cfg.host w.key ∧
    ¬ log ω w.key (signedBytes w)

@[expose] public def Unmatched (policy : Policy Ω) (log : SigningLog Ω) (ω : Ω) (cfg : Config)
    (last : State) (sent : List ServerSend) : Prop :=
  ∃ w, Evidence cfg last w ∧ policy.authorized ω cfg.host w.key ∧
    log ω w.key (signedBytes w) ∧ ¬ HasAlignedSend cfg sent w

/-- A successful, fresh reference run with no partner has at least one explicit
obligation. In particular, an earlier signature on these bytes need not be a forgery. -/
public theorem failure_cases (sample : Ω → Sample) (policy : Policy Ω) (log : SigningLog Ω)
    {ω : Ω} (fail : Observed (spec address) (fun ω => (sample ω).input)
      (Failure address policy sample) ω) :
    AtAccept address sample policy MissingFlight ω ∨
    AtAccept address sample policy (Unauthorized policy) ω ∨
    AtAccept address sample policy (NewMessage policy log) ω ∨
    AtAccept address sample policy (Unmatched policy log) ω := by
  obtain ⟨v, run, fresh, sent, accept, absent⟩ := fail
  obtain ⟨last, reached, _, connected, _⟩ := spec_acceptance run accept
  have atAccept (test : Ω → Config → State → List ServerSend → Prop)
      (holds : test ω (sample ω).config last sent) : AtAccept address sample policy test ω :=
    ⟨v, run, fresh, sent, last, accept, reached, connected, holds⟩
  by_cases existsFlight : ∃ w, Evidence (sample ω).config last w
  · obtain ⟨w, h⟩ := existsFlight
    by_cases auth : policy.authorized ω (sample ω).config.host w.key
    · by_cases prior : log ω w.key (signedBytes w)
      · right; right; right
        refine atAccept _ ⟨w, h, auth, prior, fun aligned => ?_⟩
        exact absent ⟨last, reached, connected, partner_of_aligned policy ω h auth aligned⟩
      · exact .inr (.inr (.inl (atAccept _ ⟨w, h, auth, prior⟩)))
    · exact .inr (.inl (atAccept _ ⟨w, h, auth⟩))
  · exact .inl (atAccept _ existsFlight)

private theorem union_four (d : Law Ω) {P A B C D : Ω → Prop}
    (h : ∀ ω, P ω → A ω ∨ B ω ∨ C ω ∨ D ω) :
    d.probability P ≤ d.probability A +
      (d.probability B + (d.probability C + d.probability D)) := by
  have split (X Y Z : Ω → Prop) (inc : ∀ ω, X ω → Y ω ∨ Z ω) :
      d.probability X ≤ d.probability Y + d.probability Z :=
    d.probability_le_add fun ω _ no x => (inc ω x).resolve_right no
  refine Rat.le_trans (split P A (fun ω => B ω ∨ C ω ∨ D ω) h) ?_
  apply Rat.add_le_add_left.mpr
  refine Rat.le_trans (split _ B (fun ω => C ω ∨ D ω) (fun _ h => h)) ?_
  apply Rat.add_le_add_left.mpr
  exact split _ C D (fun _ h => h)

/-- A proved decomposition, with no conjectural cryptographic bounds hidden in the
premises. Each probability on the right still requires a protocol or security argument. -/
public theorem risk_bound (verified : VerifiedImplementation address) (d : Law Ω)
    (sample : Ω → Sample) (policy : Policy Ω) (log : SigningLog Ω) :
    risk address verified.impl d sample policy ≤
      (d.probability (AtAccept address sample policy MissingFlight) +
       (d.probability (AtAccept address sample policy (Unauthorized policy)) +
        (d.probability (AtAccept address sample policy (NewMessage policy log)) +
         d.probability (AtAccept address sample policy (Unmatched policy log))))) +
      d.probability (fun ω => ¬ Covered verified (sample ω).input) := by
  refine Rat.le_trans (risk_le verified d sample policy) ?_
  apply Rat.add_le_add_right.mpr
  exact union_four d fun _ h => failure_cases sample policy log h

end TlsAuthentication.Experiment
