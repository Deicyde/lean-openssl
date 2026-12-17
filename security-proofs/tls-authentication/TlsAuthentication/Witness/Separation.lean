module

public import TlsAuthentication.Witness.Site

/-!
# An obstruction to independent unfiltered Ed25519 enrollment

TrustPolicy is a support condition. It cannot spend an error term on a
collision between the root and service key. The proof uses one atom of the
unmodified finite experiment and no assumption about signature security.
-/
namespace TlsAuthentication.Witness.Site
open Targets Foundations Conditional
attribute [local irreducible] law key secret credential publicKey bytes

/-- Every 64-byte seed extends to at least one atom, irrespective of the
issuer, responder, verifier, or behavior of the reference implementation. -/
public theorem supported_seed (seed : Bytes) (len : seed.length = 64) :
    ∃ ω, law.support ω ∧ ω.1.1 = seed := by
  refine ⟨((seed, List.replicate 96 0), List.replicate (65*256) 0), ?_, rfl⟩
  rw [support]
  exact ⟨⟨len, List.length_replicate⟩, List.length_replicate⟩

/-- The issuer has to decode to a key distinct from the active leaf key
on each possible enrollment, including seeds of negligible probability. -/
public theorem root_separates {issue : Issuer} {r : Responder}
    (trust : TrustPolicy (deployment issue r).game (enrollment issue).book)
    (seed : Bytes) (len : seed.length = 64) :
    ∃ root ca, Spec.X509.decode (chain issue seed).root = some root ∧
      Authority.keyOf root = some ca ∧ key seed ≠ ca := by
  obtain ⟨ω, hw, rfl⟩ := supported_seed seed len
  obtain ⟨_, cert, ca, read, pub, _, _, apart⟩ :=
    (trust ω hw).2.2.1 (chain issue ω.1.1).root (List.mem_singleton_self _)
  exact ⟨cert, ca, read, pub, apart (grant ω.1.1) (List.mem_singleton_self _)⟩

/-- This candidate always uses the root key derived directly from the first
32 bytes. A failed decode cannot rescue it since trust also requires decoding. -/
@[expose] public def DirectEdRoot (issue : Issuer) : Prop :=
  ∀ caSeed service cert, Spec.X509.decode (issue caSeed service).root = some cert →
    Authority.keyOf cert = some (.ed25519 (Spec.Ed25519.publicKey caSeed))

private theorem equal_halves :
    half (List.replicate 64 0) 0 = half (List.replicate 64 0) 32 := by
  ext i hi
  have a : 0 + i < 64 := by omega
  have b : 32 + i < 64 := by omega
  simp only [half, Vector.getElem_ofFn, List.getElem?_replicate, a, b, ↓reduceIte]

public theorem direct_root_impossible {issue : Issuer} (direct : DirectEdRoot issue)
    (r : Responder) : ¬ TrustPolicy (deployment issue r).game (enrollment issue).book := by
  intro trust
  obtain ⟨cert, ca, read, pub, apart⟩ := root_separates trust (List.replicate 64 0)
    List.length_replicate
  have eq := direct _ _ cert read
  rw [equal_halves] at eq
  unfold key at apart
  exact apart (Option.some.inj (eq.symm.trans pub))

public theorem direct_not_realizable {issue : Issuer} (direct : DirectEdRoot issue)
    (r : Responder) (v : Spec.TlsConn.VerifiedImplementation (deployment issue r).address) :
    ¬ Realizable (deployment issue r) (plan issue r) (enrollment issue) v := by
  rintro ⟨_, _, _, h⟩
  exact direct_root_impossible direct r h.environment.trust

end TlsAuthentication.Witness.Site
