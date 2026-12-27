module

public import TlsAuthentication.Foundations.PathAlias
public import TlsAuthentication.Witness.Example
import all TlsAuthentication.Witness.Issuance
import all TlsAuthentication.Witness.Example
import all X509

/-!
# Canonical signed encodings for the concrete authority

Both issuer branches build their own signed root and leaf from the checked
templates. No restriction is placed on the encoding of peer-supplied bytes.
-/

namespace TlsAuthentication.Witness.Site.Example
open Targets Foundations Issuance

attribute [local irreducible] Spec.X509.decode

private theorem canonical_pair (sk pk : Seed) :
    Authority.Canonical (book ⟨(root templates sk).encode,(leaf templates sk pk).encode⟩) := by
  intro e member child parsed
  simp only [book,List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl
  · have fmt := root_format sk
    have eq := Option.some.inj (parsed.symm.trans (decode_root templates sk fmt))
    rw [eq]
    exact Issuance.valid sk templates.root templates.root.subject
      (Spec.Ed25519.publicKey sk) fmt
  · have fmt := leaf_format sk pk
    have eq := Option.some.inj (parsed.symm.trans (decode_leaf templates sk pk fmt))
    rw [eq]
    exact Issuance.valid sk templates.leaf templates.root.subject pk fmt

/-- Every issuer-ledger child decodes to a valid DER certificate, for all
enrollment bytes and every backup derivation including a fallback selection. -/
public theorem canonical (derive : Derive) (seed : Bytes) :
    Authority.Canonical (book (chain (issuer derive) seed)) := by
  let sk := half seed 0
  let pk := Spec.Ed25519.publicKey (half seed 32)
  unfold chain issuer Direct.issuedSite selectIssuer selectCandidate
  split
  · exact canonical_pair (derive sk) pk
  · exact canonical_pair sk pk

/-- The enrollment sampler presents the same two-entry ledger. -/
public theorem enrollment_canonical (derive : Derive) (ω : Tape) :
    Authority.Canonical ((enrollment (issuer derive)).book ω) :=
  canonical derive ω.1.1

end TlsAuthentication.Witness.Site.Example
