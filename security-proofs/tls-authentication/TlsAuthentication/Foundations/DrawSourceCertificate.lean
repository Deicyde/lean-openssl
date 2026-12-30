module

public import TlsAuthentication.Foundations.DrawSourceWidths
public import TlsAuthentication.Foundations.DrawChain
import all TlsAuthentication.Certificate
import all TlsAuthentication.Signature
import all tls.ClientComp
import all tls.CertificatePolicy
import all tls.Messages.Authentication
import all tls.Messages.Validation
import all CertChain
import all Signature
import all Ecdsa
import all EcdsaDraws

/-! # The two phases of certificate randomness

After the public 16-byte requests made by the path builder, every
remaining request is private. The blinding loops may repeat, but the
set of lengths is fixed by the policy checks and the TLS signature table.
-/

namespace TlsAuthentication.Targets.Recorder.DrawSource
open Spec.TlsConn Spec.Tlsext Progress

@[expose] public def asks (t : Trace) := (replies t).map Prod.fst

@[expose] public def privateRequests (ns : List Nat) : List Request :=
  ns.map fun n => (.privateDrbg,n)

@[expose] public def Sizes (ns : List Nat) := ∀ n ∈ ns, n ∈ widths .privateDrbg

private def Private {α : Type} (p : ClientComp α) : Prop :=
  ∀ {t z u}, Runs p t z u → ∃ ns, Sizes ns ∧ asks t = privateRequests ns ++ asks u

namespace Private
variable {α β : Type}

private theorem pure (a : α) : Private (ClientComp.pure a) := by
  intro t z u h
  cases h
  exact ⟨[],by simp [Sizes],rfl⟩

private theorem bind {p : ClientComp α} {f : α → ClientComp β}
    (a : Private p) (b : ∀ x, Private (f x)) : Private (p >>= f) := by
  intro t z u h
  obtain ⟨x,_,hp,hf⟩ := Runs.bind_iff.mp h
  obtain ⟨xs,hs,ep⟩ := a hp
  obtain ⟨ys,ht,ef⟩ := b x hf
  refine ⟨xs ++ ys,fun n m => (List.mem_append.mp m).elim (hs n) (ht n),?_⟩
  simp only [ep,ef,privateRequests,List.map_append,List.append_assoc]

private theorem fold {f : α → β → ClientComp α} (xs : List β) (a : α)
    (step : ∀ acc x, Private (f acc x)) : Private (xs.foldlM f a) := by
  induction xs generalizing a with
  | nil => exact pure _
  | cons b bs ih =>
    rw [List.foldlM_cons]
    exact bind (step a b) ih

private theorem priv {n : Nat} (size : n ∈ widths .privateDrbg) :
    Private (pathDraws.priv n) := by
  change Private (ClientComp.perform (.draw .privateDrbg n) >>= fun bs => .pure (some bs))
  refine bind ?_ (fun _ => pure _)
  intro t z u h
  obtain rfl := Runs.perform_iff.mp h
  exact ⟨[n],by simpa [Sizes] using size,rfl⟩

section Ecdsa
open Spec.Ecdsa

private theorem choice {p : Prop} [Decidable p] {x y : ClientComp α}
    (left : Private x) (right : Private y) : Private (if p then x else y) := by
  split
  · exact left
  · exact right

private theorem below (p n : Nat) (size : blindBytes p ∈ widths .privateDrbg) :
    Private (belowDraw.go pathDraws.priv p n) := by
  induction n with
  | zero => rw [belowDraw.go]; exact pure _
  | succ n ih =>
    rw [belowDraw.go]
    apply bind (priv size)
    rintro (_ | bytes)
    · exact pure _
    · dsimp only
      exact choice (pure _) (choice (pure _) ih)

private theorem blind (c : Curve) (n : Nat) (size : blindBytes c.p ∈ widths .privateDrbg) :
    Private (blinding pathDraws.priv pathDraws.loops (c := c) n) := by
  induction n with
  | zero =>
    rw [blinding]
    intro t z u h
    change Runs (.loops : ClientComp _) t z u at h
    cases h
  | succ n ih =>
    rw [blinding]
    apply bind (below c.p 100 size)
    rintro (_ | x)
    · exact pure _
    · dsimp only
      split
      · exact ih
      exact pure _

private theorem inversion (c : Curve) (size : blindBytes c.p ∈ widths .privateDrbg) :
    Private (inversionDraws pathDraws.priv pathDraws.loops (c := c)) := by
  unfold inversionDraws
  split
  · exact bind (blind c _ size) (fun _ => pure _)
  · exact pure _

private theorem mul {c : Curve} (u : Nat) (Q : Point c) (v : Nat)
    (size : blindBytes c.p ∈ widths .privateDrbg) :
    Private (mulDraws pathDraws.priv pathDraws.loops u Q v) := by
  unfold mulDraws
  apply bind (inversion c size)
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
    apply bind (blind c _ size)
    rintro (_ | _) <;> exact pure _
  · rintro ⟨(_ | _),_⟩ <;> exact pure _

private theorem compute {c : Curve} (Q : Point c) (u v : Spec.ZMod c.n)
    (size : blindBytes c.p ∈ widths .privateDrbg) :
    Private (openSslX pathDraws.priv pathDraws.loops Q u v) := by
  unfold openSslX
  apply bind (mul _ _ _ size)
  rintro (_ | R)
  · exact pure _
  · dsimp only
    split
    · exact pure _
    split
    · exact pure _
    apply bind (inversion c size)
    intro ok
    split <;> exact pure _

private theorem ecdsa (H : Spec.HashFunction) (c : Curve) (Q : Point c)
    (sig msg : Bytes) (size : blindBytes c.p ∈ widths .privateDrbg) :
    Private (pathDraws.verifyEcdsa H c Q sig msg) := by
  unfold Spec.CertChain.Draws.verifyEcdsa verifyOpenSsl verifyDerWith
  split
  · unfold verifyWith
    split
    · exact pure _
    exact bind (compute _ _ _ size) (fun _ => pure _)
  exact pure _

end Ecdsa

section Path
open Spec.CertChain Spec.TlsClient

private theorem issuer (spki : Spec.X509.SubjectPublicKeyInfo) (cert : Spec.X509.Certificate)
    (strong : keyStrongEnough spki = true) :
    Private (Spec.Keys.certificateSignedByWith pathDraws.verifyEcdsa spki cert) := by
  unfold Spec.Keys.certificateSignedByWith
  split
  · rename_i key found
    unfold Spec.Keys.verifySignatureWith
    split
    · exact pure _
    split <;> try exact pure _
    split
    · apply ecdsa
      rw [keyStrongEnough,found] at strong
      simp only [Bool.and_eq_true,decide_eq_true_eq] at strong
      exact issuer_width strong.2 found
    · exact pure _
  exact pure _

private theorem edges (now : Spec.Calendar.DateTime)
    (pairs : List (Spec.X509.Certificate × Spec.X509.Certificate))
    (strong : ∀ p ∈ pairs, keyStrongEnough p.2.tbsCertificate.subjectPublicKeyInfo = true) :
    Private (checkSignaturesAndTimes.go pathDraws now pairs) := by
  induction pairs with
  | nil => rw [checkSignaturesAndTimes.go]; exact pure _
  | cons pair rest ih =>
    obtain ⟨child,parent⟩ := pair
    rw [checkSignaturesAndTimes.go]
    split
    · exact pure _
    apply bind (issuer _ _ (strong _ List.mem_cons_self))
    intro ok
    split
    · split
      · exact pure _
      exact ih (fun p hp => strong p (List.mem_cons_of_mem _ hp))
    exact pure _

private theorem strong_issuers {chain : List Spec.X509.Certificate}
    {ref : Spec.CertMatch.ReferenceIdentifier} (client : clientChecks ref chain = none) :
    ∀ p ∈ (issuedBy chain).reverse,
      keyStrongEnough p.2.tbsCertificate.subjectPublicKeyInfo = true := by
  rintro ⟨child,parent⟩ mem
  have tail := (List.of_mem_zip (List.mem_reverse.mp mem)).2
  obtain ⟨i,hi,rfl⟩ := List.mem_iff_getElem.mp tail
  have idx : ((chain.drop 1)[i],1+i) ∈ chain.zipIdx := by
    rw [List.mk_mem_zipIdx_iff_getElem?,List.getElem_drop]
    exact List.getElem?_eq_getElem _
  unfold clientChecks at client
  split at client
  · contradiction
  rename_i passed
  have clear := List.any_eq_false.mp (Bool.eq_false_iff.mpr passed) _ idx
  simp at clear
  simpa using clear.1 (by omega)

private theorem validate (ref : Spec.CertMatch.ReferenceIdentifier)
    (now : Spec.Calendar.DateTime) (chain : List Spec.X509.Certificate) :
    Private (validatePath pathDraws serverPurpose (clientChecks ref) now chain) := by
  unfold validatePath
  split
  · exact pure _
  rename_i both
  have check : clientChecks ref chain = none := by
    cases ext : checkExtensions serverPurpose chain with
    | some _ => rw [ext] at both; contradiction
    | none => rw [ext] at both; exact both
  apply bind
  · unfold checkSignaturesAndTimes
    split
    · exact pure _
    exact edges _ _ (strong_issuers check)
  · rintro (_ | _) <;> exact pure _

private theorem check_signature (s : Session) (k : Key) (cv : Spec.TlsClient.CertificateVerify) :
    Private (checkCertificateVerify s k cv) := by
  unfold checkCertificateVerify certificateVerifyIsValidWith
  split
  · exact pure _
  unfold verifySignatureWith
  cases k <;> try exact pure _
  case rsa =>
    cases eq : rsaPssRsaeSchemes.lookup cv.algorithm <;> exact pure _
  case ec c q =>
    cases eq : ecdsaSchemes.lookup cv.algorithm with
    | none => exact pure _
    | some d =>
      obtain ⟨curve,digest⟩ := d
      dsimp only
      split
      · exact pure _
      rename_i same
      have heq : c = curve := by simpa using same
      subst curve
      apply ecdsa
      exact signature_width eq

end Path
end Private

open Spec.CertChain Spec.TlsClient

private theorem publicDraws (ls : List Nat) {t u : Trace}
    (run : Runs (forIn ls PUnit.unit fun _ _ => do
      let some _ ← pathDraws.pub 16 | pathDraws.loops
      pure (ForInStep.yield PUnit.unit)) t PUnit.unit u) :
    asks t = List.replicate ls.length (.publicDrbg,16) ++ asks u := by
  induction ls generalizing t with
  | nil => rw [List.forIn_nil] at run; cases run; rfl
  | cons x xs ih =>
    rw [List.forIn_cons] at run
    obtain ⟨_,_,one,rest⟩ := Runs.bind_iff.mp run
    cases one with
    | act bs ret =>
      cases ret
      rw [List.length_cons,List.replicate_succ,List.cons_append]
      exact congrArg (List.cons _) (ih rest)

/-- A checked path consumes exactly the path builder's public requests,
then only private blinding requests for policy-approved issuers. -/
public theorem path {anchors sent chain : List Spec.X509.Certificate} {leaf : Spec.X509.Certificate}
    {now : Spec.Calendar.DateTime} {ref : Spec.CertMatch.ReferenceIdentifier} {t u : Trace}
    (run : Runs (serverCertificatePath pathDraws anchors sent leaf now ref) t (.ok chain) u) :
    ∃ ns, Sizes ns ∧ asks t = List.replicate (buildPathWithDraws now anchors sent leaf).2
      (.publicDrbg,16) ++ privateRequests ns ++ asks u := by
  unfold serverCertificatePath at run
  split at run
  · cases run
  cases built : buildPathWithDraws now anchors sent leaf with
  | mk result count =>
    rw [built] at run
    obtain ⟨⟨⟩,_,pub,after⟩ := Runs.bind_iff.mp run
    have front := publicDraws _ pub
    rw [List.length_range] at front
    cases result with
    | none => cases after
    | some certs =>
      obtain ⟨out,_,valid,last⟩ := Runs.bind_iff.mp after
      obtain ⟨ns,sized,eq⟩ := Private.validate _ _ _ valid
      cases out with
      | some _ => cases last
      | none =>
        cases last
        exact ⟨ns,sized,by rw [front,eq,List.append_assoc]⟩

/-- The signature verification following the path adds no public requests. -/
public theorem signature {s a : Session} {k : Key} {m : Handshake} {t u : Trace}
    (run : Runs (verifyServerSignature s k m) t a u) :
    ∃ ns, Sizes ns ∧ asks t = privateRequests ns ++ asks u := by
  obtain ⟨_,cv,_,_,_,verified⟩ := run.signature_checked
  exact Private.check_signature s k cv verified

end TlsAuthentication.Targets.Recorder.DrawSource
