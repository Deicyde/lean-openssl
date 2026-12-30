module

public import TlsAuthentication.Foundations.SignHandleEncoding
import all TlsAuthentication.Foundations.Signatures
import all TlsAuthentication.Certificate
import all tls.Messages.Validation
import all tls.ClientComp
import all Ecdsa
import all EcdsaDraws
import all CertChain

/-!
# A uniform bound on the accepted signature, before charging the answer

The two verification modes have the same length checks. This argument
uses only the checks preceding the point calculation, with no assumption
about the distribution of verifier draws.
-/

namespace TlsAuthentication.Foundations.Signatures.Order
open Targets Targets.Recorder Circuit Composition Experiment Spec.TlsConn
open Spec.TlsClient Spec.Tlsext Spec.Ecdsa

namespace Payload

variable {sig msg : Bytes} {key : Key} {alg : SignatureScheme}

private theorem checked {M : Type → Type} [Monad M] (ok : M Bool → Prop)
    (returns : ∀ b, ok (pure b) → b = true)
    (test : Verifier M)
    (der : ∀ H c Q, ∃ f, test H c Q sig msg = verifyDerWith H c Q f sig msg)
    (pass : ok (verifySignatureWith test key alg msg sig)) :
    sig.length ≤ 2048 := by
  unfold verifySignatureWith at pass
  have bad (h : ok (pure false)) : False := Bool.false_ne_true (returns _ h)
  cases key <;> try exact (bad pass).elim
  case rsa n e =>
    cases eq : rsaPssRsaeSchemes.lookup alg with
    | none => rw [eq] at pass; exact (bad pass).elim
    | some digest =>
      rw [eq] at pass
      exact rsa_length (H := Spec.Sha2.hashFunction digest) (n := Spec.Modarith.os2ip n)
        (e := Spec.Modarith.os2ip e) (msg := msg) (salt := (Spec.Sha2.hashFunction digest).L)
        (returns _ pass)
  case ed25519 A =>
    dsimp only at pass
    split at pass
    · omega
    · have h := returns _ pass
      simp at h
  case ec c Q =>
    cases eq : ecdsaSchemes.lookup alg with
    | none => rw [eq] at pass; exact (bad pass).elim
    | some pair =>
      obtain ⟨curve,digest⟩ := pair
      rw [eq] at pass
      dsimp only at pass
      split at pass
      · exact (bad pass).elim
      rename_i same
      have heq : c = curve := by simpa using same
      subst curve
      obtain ⟨f,hf⟩ := der (Spec.Sha2.hashFunction digest) c Q
      rw [hf,verifyDerWith] at pass
      split at pass
      · rename_i r s parsed
        unfold verifyWith at pass
        split at pass
        · exact (bad pass).elim
        rename_i valid
        exact Nat.le_trans (ec_length eq parsed (by simpa using valid)) (by decide)
      exact (bad pass).elim

public theorem accepts_length (pass : Accepts key alg msg sig) : sig.length ≤ 2048 := by
  rcases pass with standard | ⟨xs,ys,draws⟩
  · exact checked (M := Id) (key := key) (alg := alg) (msg := msg) (fun b => b = true)
      (fun _ h => h) verifyDer (fun _ c Q => ⟨standardX c Q,rfl⟩) standard
  exact checked (M := ClientComp) (key := key) (alg := alg) (msg := msg)
    (fun m => Runs m xs true ys) (fun _ h => (Runs.pure_iff.mp h).1)
    pathDraws.verifyEcdsa (fun _ _ Q => ⟨openSslX pathDraws.priv pathDraws.loops Q,rfl⟩) draws

end Payload

namespace Online

variable {Ω S : Type} {d : Deployment Ω S} {plan : ServicePlan S}
  {en : Enrollment Ω} {q : Resources} {a : d.Attacker} {z : Advice d}

public theorem terminal_signature_length (env : Conditional.Environment d plan en q)
    (v : Supported d plan q a z) : (needed a.val.length v).right.length ≤ 2048 := by
  obtain ⟨v,hw,hit⟩ := v
  have cell := hit
  obtain ⟨fixed,_,x,run,yes,_,last,t,b,w,cap,allow,_⟩ := hit
  have trace : Recorded d plan a z v x w := ⟨hw,fixed,run,yes,last,t,b,cap⟩
  rw [needed,live,Synthesis.tape_eq _ cell run]
  obtain ⟨_,_,_,_,_,_,_,_,_,_,accepted⟩ := copies_verified cap (policy_final env trace allow)
  exact Payload.accepts_length accepted

end Online
end TlsAuthentication.Foundations.Signatures.Order
