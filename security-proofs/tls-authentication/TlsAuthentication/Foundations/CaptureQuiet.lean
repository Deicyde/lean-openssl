module

public import TlsAuthentication.Foundations.ShapeDefs
import all TlsAuthentication.Certificate
import all TlsAuthentication.Signature
import all tls.ClientComp
import all tls.Messages.ClientHello
import all tls.CertificatePolicy
import all tls.Messages.Authentication
import all tls.Messages.Validation
import all CertChain
import all Signature
import all Ecdsa
import all EcdsaDraws

/-! # The validator cannot inject handshake traffic

These proofs track only the effects of the existing certificate path and
signature verifiers. Their arithmetic, validity tests and random answers
are arbitrary. An internal draw consumes no wire message.
-/

namespace TlsAuthentication.Targets.Recorder

open Spec.TlsConn Spec.Tlsext

@[expose] public def Still {α : Type} (p : ClientComp α) : Prop :=
  ∀ {t z u}, Runs p t z u → visible t = visible u

namespace Still
variable {α β : Type}

public theorem pure (a : α) : Still (ClientComp.pure a) := by
  intro t z u h
  cases h
  rfl

public theorem bind {p : ClientComp α} {f : α → ClientComp β}
    (a : Still p) (b : ∀ x, Still (f x)) : Still (p >>= f) := by
  intro t z u h
  obtain ⟨x,_,hp,hf⟩ := Runs.bind_iff.mp h
  exact (a hp).trans (b x hf)

private theorem fold {f : α → β → ClientComp α} (xs : List β) (a : α)
    (step : ∀ acc x, Still (f acc x)) : Still (xs.foldlM f a) := by
  induction xs generalizing a with
  | nil => exact pure _
  | cons b bs ih =>
    rw [List.foldlM_cons]
    exact bind (step a b) ih

private theorem draw (src : RandomSource) (n : Nat) :
    Still (ClientComp.perform (.draw src n)) := by
  intro t z u h
  obtain rfl := Runs.perform_iff.mp h
  rfl

private theorem priv (n : Nat) : Still (pathDraws.priv n) := by
  change Still (ClientComp.perform (.draw .privateDrbg n) >>= fun bs => .pure (some bs))
  exact bind (draw _ _) (fun _ => pure _)

private theorem pub (n : Nat) : Still (pathDraws.pub n) := by
  change Still (ClientComp.perform (.draw .publicDrbg n) >>= fun bs => .pure (some bs))
  exact bind (draw _ _) (fun _ => pure _)

section Ecdsa
open Spec.Ecdsa

private theorem choice {p : Prop} [Decidable p] {x y : ClientComp α}
    (left : Still x) (right : Still y) : Still (if p then x else y) := by
  split
  · exact left
  · exact right

private theorem below (p n : Nat) : Still (belowDraw.go pathDraws.priv p n) := by
  induction n with
  | zero => rw [belowDraw.go]; exact pure _
  | succ n ih =>
    rw [belowDraw.go]
    apply bind (priv _)
    rintro (_ | bytes)
    · exact pure _
    · dsimp only
      exact choice (pure _) (choice (pure _) ih)

private theorem blind (c : Curve) (n : Nat) :
    Still (blinding pathDraws.priv pathDraws.loops (c := c) n) := by
  induction n with
  | zero =>
    rw [blinding]
    intro t z u h
    change Runs (.loops : ClientComp _) t z u at h
    cases h
  | succ n ih =>
    rw [blinding]
    apply bind (below c.p 100)
    rintro (_ | x)
    · exact pure _
    · dsimp only
      split
      · exact ih
      exact pure _

private theorem inversion (c : Curve) :
    Still (inversionDraws pathDraws.priv pathDraws.loops (c := c)) := by
  unfold inversionDraws
  split
  · exact bind (blind c _) (fun _ => pure _)
  · exact pure _

private theorem mul {c : Curve} (u : Nat) (Q : Point c) (v : Nat) :
    Still (mulDraws pathDraws.priv pathDraws.loops u Q v) := by
  unfold mulDraws
  apply bind (inversion c)
  intro ok
  dsimp only
  split
  · exact pure _
  apply bind
  · apply fold
    intro acc i
    apply fold
    rintro sum ⟨digits,p⟩
    dsimp only
    split
    · exact pure _
    split
    · exact pure _
    apply bind (blind c _)
    rintro (_ | _) <;> exact pure _
  · rintro ⟨(_ | _),_⟩ <;> exact pure _

private theorem compute {c : Curve} (Q : Point c) (u v : Spec.ZMod c.n) :
    Still (openSslX pathDraws.priv pathDraws.loops Q u v) := by
  unfold openSslX
  apply bind (mul _ _ _)
  rintro (_ | R)
  · exact pure _
  · dsimp only
    split
    · exact pure _
    split
    · exact pure _
    apply bind (inversion c)
    intro ok
    split <;> exact pure _

public theorem ecdsa (H : Spec.HashFunction) (c : Curve) (Q : Point c)
    (sig msg : Bytes) : Still (pathDraws.verifyEcdsa H c Q sig msg) := by
  unfold Spec.CertChain.Draws.verifyEcdsa verifyOpenSsl verifyDerWith
  split
  · unfold verifyWith
    split
    · exact pure _
    exact bind (compute _ _ _) (fun _ => pure _)
  exact pure _

end Ecdsa

section Path
open Spec.CertChain Spec.TlsClient

private theorem issuer (spki : Spec.X509.SubjectPublicKeyInfo) (cert : Spec.X509.Certificate) :
    Still (Spec.Keys.certificateSignedByWith pathDraws.verifyEcdsa spki cert) := by
  unfold Spec.Keys.certificateSignedByWith
  split
  · unfold Spec.Keys.verifySignatureWith
    split
    · exact pure _
    split <;> first | exact pure _ | (split <;> first | exact pure _ | exact ecdsa _ _ _ _ _)
  exact pure _

private theorem edges (now : Spec.Calendar.DateTime)
    (pairs : List (Spec.X509.Certificate × Spec.X509.Certificate)) :
    Still (checkSignaturesAndTimes.go pathDraws now pairs) := by
  induction pairs with
  | nil => rw [checkSignaturesAndTimes.go]; exact pure _
  | cons pair rest ih =>
    obtain ⟨child,parent⟩ := pair
    rw [checkSignaturesAndTimes.go]
    split
    · exact pure _
    apply bind (issuer _ _)
    intro ok
    split
    · split
      · exact pure _
      exact ih
    exact pure _

private theorem validate (purpose : Bool → Spec.X509.Certificate → Bool)
    (check : List Spec.X509.Certificate → Option Spec.CertChain.Failure)
    (now : Spec.Calendar.DateTime) (chain : List Spec.X509.Certificate) :
    Still (validatePath pathDraws purpose check now chain) := by
  unfold validatePath
  split
  · exact pure _
  apply bind
  · unfold checkSignaturesAndTimes
    split
    · exact pure _
    exact edges _ _
  · rintro (_ | _) <;> exact pure _

private theorem publicDraws (ls : List Nat) :
    Still (forIn ls PUnit.unit fun _ _ => do
      let some _ ← pathDraws.pub 16 | pathDraws.loops
      Pure.pure (ForInStep.yield PUnit.unit)) := by
  induction ls with
  | nil => rw [List.forIn_nil]; exact pure _
  | cons x xs ih =>
    rw [List.forIn_cons]
    apply bind
    · apply bind (pub _)
      rintro (_ | bytes)
      · intro t z u h
        change Runs (.loops : ClientComp _) t z u at h
        cases h
      exact pure _
    · rintro (⟨⟩ | ⟨⟩)
      · exact pure _
      exact ih

public theorem path (anchors sent : List Spec.X509.Certificate) (leaf : Spec.X509.Certificate)
    (now : Spec.Calendar.DateTime) (name : Spec.CertMatch.ReferenceIdentifier) :
    Still (serverCertificatePath pathDraws anchors sent leaf now name) := by
  unfold serverCertificatePath
  split
  · exact pure _
  cases built : buildPathWithDraws now anchors sent leaf with
  | mk path draws =>
    apply bind (publicDraws _)
    rintro ⟨⟩
    cases path with
    | none => exact pure _
    | some chain =>
      apply bind (validate _ _ _ _)
      rintro (_ | _) <;> exact pure _

public theorem check_signature (s : Session) (k : Key) (cv : Spec.TlsClient.CertificateVerify) :
    Still (checkCertificateVerify s k cv) := by
  unfold checkCertificateVerify certificateVerifyIsValidWith
  split
  · exact pure _
  unfold verifySignatureWith
  cases k <;> try exact pure _
  case rsa =>
    cases eq : rsaPssRsaeSchemes.lookup cv.algorithm <;> exact pure _
  case ec =>
    cases eq : ecdsaSchemes.lookup cv.algorithm with
    | none => exact pure _
    | some d =>
      obtain ⟨curve,digest⟩ := d
      dsimp only
      exact choice (pure _) (ecdsa _ _ _ _ _)

end Path

section Hello

private theorem internal {α : Type} (v : Option α) : Still (orInternal v) := by
  cases v with
  | some a => exact pure a
  | none => intro t z u h; cases h

private theorem share (g : NamedGroup) : Still (keyShare g) := by
  unfold keyShare
  split
  · apply bind (draw _ _)
    intro bytes
    apply bind (internal _)
    intro d
    apply bind (internal _)
    intro z
    split
    · intro t x u h; cases h
    apply bind (draw _ _)
    intro scalar
    apply bind (internal _)
    intro a
    split
    · exact bind (internal _) (fun _ => pure _)
    · intro t x u h; cases h
  · split
    · apply bind (draw _ _)
      intro scalar
      apply bind (internal _)
      intro a
      exact bind (internal _) (fun _ => pure _)
    · intro t x u h; cases h

private theorem shares (groups : List NamedGroup) (saved : List (KeyShareEntry × PrivateKey)) :
    Still (List.mapM.loop keyShare groups saved) := by
  induction groups generalizing saved with
  | nil => exact pure _
  | cons g gs ih => exact bind (share g) (fun x => ih (x :: saved))

public theorem first (cfg : Config) : Still (buildClientHello cfg) := by
  unfold buildClientHello
  apply bind (draw _ _)
  intro random
  apply bind (draw _ _)
  intro sid
  apply bind (shares cfg.keyShareGroups [])
  intro keys
  apply bind (internal _)
  intro r
  apply bind (internal _)
  rintro ⟨_,_⟩
  exact pure _

public theorem second (cfg : Config) (h : Hello) (retry : ServerHello) :
    Still (buildClientHello2 cfg h retry) := by
  unfold buildClientHello2
  dsimp only
  split
  case' h_2 =>
    apply bind (internal _)
    intro g
    apply bind (share g)
    intro key
  all_goals
    apply bind (pure _)
    intro keys
    apply bind (internal _)
    rintro ⟨_,_⟩
    exact pure _

end Hello

/-- The certificate path and CertificateVerify consume only private
actions in the trace. This holds uniformly over all supported leaf types. -/
public theorem signature {s a : Session} {k : Key} {m : Handshake} {t u : Trace}
    (h : Runs (verifyServerSignature s k m) t a u) :
    visible t = visible u := by
  obtain ⟨_,cv,_,_,_,verified⟩ := h.signature_checked
  exact check_signature s k cv verified

public theorem certificate {cfg : Config} {now : Nat} {s : Session} {m : Handshake}
    {k : Key} {t u : Trace} (h : CertificateAccepted cfg now s m k t u) :
    visible t = visible u := by
  obtain ⟨_,_,_,_,_,verified⟩ := h
  exact path _ _ _ _ _ verified

end Still

private theorem traffic_visible (t : Trace) : Wire.traffic (visible t) = Wire.traffic t := by
  induction t with
  | nil => rfl
  | cons head tail ih =>
    cases head with
    | incoming m => exact congrArg (List.cons (.incoming m)) ih
    | action op reply =>
      cases op <;> first | exact ih | exact congrArg (List.cons _) ih

@[expose] public def Quiet {α : Type} (p : ClientComp α) : Prop :=
  ∀ {t z u}, Runs p t z u → Wire.traffic t = Wire.traffic u

namespace Quiet
variable {α β : Type}

public theorem pure (a : α) : Quiet (ClientComp.pure a) := by
  intro t z u h
  cases h
  rfl

public theorem bind {p : ClientComp α} {f : α → ClientComp β}
    (a : Quiet p) (b : ∀ x, Quiet (f x)) : Quiet (p >>= f) := by
  intro t z u h
  obtain ⟨x,_,hp,hf⟩ := Runs.bind_iff.mp h
  exact (a hp).trans (b x hf)


private theorem project {p : ClientComp α} (h : Still p) : Quiet p := by
  intro t z u run
  rw [← traffic_visible t, h run, traffic_visible]

public theorem first (cfg : Config) : Quiet (buildClientHello cfg) :=
  project (Still.first cfg)

public theorem second (cfg : Config) (h : Hello) (retry : ServerHello) :
    Quiet (buildClientHello2 cfg h retry) :=
  project (Still.second cfg h retry)

open Spec.Ecdsa in
public theorem ecdsa (H : Spec.HashFunction) (c : Curve) (Q : Point c)
    (sig msg : Bytes) : Quiet (pathDraws.verifyEcdsa H c Q sig msg) :=
  project (Still.ecdsa H c Q sig msg)

open Spec.CertChain Spec.TlsClient in
public theorem path (anchors sent : List Spec.X509.Certificate) (leaf : Spec.X509.Certificate)
    (now : Spec.Calendar.DateTime) (name : Spec.CertMatch.ReferenceIdentifier) :
    Quiet (serverCertificatePath pathDraws anchors sent leaf now name) :=
  project (Still.path anchors sent leaf now name)

public theorem check_signature (s : Session) (k : Key) (cv : Spec.TlsClient.CertificateVerify) :
    Quiet (checkCertificateVerify s k cv) :=
  project (Still.check_signature s k cv)

public theorem signature {s a : Session} {k : Key} {m : Handshake} {t u : Trace}
    (h : Runs (verifyServerSignature s k m) t a u) :
    Wire.traffic t = Wire.traffic u := by
  rw [← traffic_visible t, Still.signature h, traffic_visible]

public theorem certificate {cfg : Config} {now : Nat} {s : Session} {m : Handshake}
    {k : Key} {t u : Trace} (h : CertificateAccepted cfg now s m k t u) :
    Wire.traffic t = Wire.traffic u := by
  rw [← traffic_visible t, Still.certificate h, traffic_visible]

end Quiet
end TlsAuthentication.Targets.Recorder
