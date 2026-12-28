module

public import TlsAuthentication.Foundations.ReplayInputPublic
import all TlsAuthentication.Foundations.ReplayInputPublic

/-!
# What the public wires reveal in the signature experiment

The directory encodes certificate indices. The published-certificate
condition ties the unencoded public keys to those indices, so it is
essential when recovering a full input. The row count below also allows
zero padding and bit strings with no supported enrollment.
-/

namespace TlsAuthentication.Foundations.Signatures
open Targets Circuit Composition
open scoped Classical

/-- Local consistency of each directory key with the certificate at its
public index. This is the first half of the existing Published condition. -/
@[expose] public def Indexed (p : PublicInput) : Prop :=
  ∀ g ∈ p.directory, ∃ der cert, p.publicCertificates[g.certificateIndex]? = some der ∧
    Spec.X509.decode der = some cert ∧
    Spec.Keys.publicKey cert.tbsCertificate.subjectPublicKeyInfo = some g.key

private theorem at_index {p : PublicInput} (h : Indexed p) :
    ∀ g ∈ p.directory,
      ReplayInput.lookup p.publicCertificates g.certificateIndex = some g.key := by
  intro g hg
  obtain ⟨der, cert, pos, dec, key⟩ := h g hg
  simp [ReplayInput.lookup, pos, dec, key]

/-- No length side channel or extra suffix is required. -/
public theorem public_input_eq {x y : PublicInput} (hx : Indexed x) (hy : Indexed y)
    (same : ∀ i, wire (initialBits x) i = wire (initialBits y) i) : x = y := by
  refine (ReplayInput.initial (a := []) (b := []) (at_index hx) (at_index hy) ?_).1
  simpa only [List.append_nil] using (show ReplayInput.Same (initialBits x) (initialBits y) from same)

variable {Ω S : Type} {d : Deployment Ω S} {en : Enrollment Ω} {u v : Ω}

/-- In the signature game, equality of zero-filled reads fixes the public
input, including every verification key in its original directory order. -/
public theorem input_eq (reg : Registered d en) (hu : d.law.support u) (hv : d.law.support v)
    (same : ∀ i, wire (initialBits (d.publicInput u)) i = wire (initialBits (d.publicInput v)) i) :
    d.publicInput u = d.publicInput v :=
  public_input_eq (reg.handles u hu).1 (reg.handles v hv).1 same

/-- A single key per row covers all supported realizations of that row.
No enrollment or key is assumed for an unsupported bit string. -/
public theorem wires_mass (reg : Registered d en) (rand : RandomizedEnrollment d en)
    (xs : List Bits) :
    d.law.probability (fun ω => ∃ bits ∈ xs,
      ReplayInput.Same (initialBits (d.publicInput ω)) bits) ≤
        (xs.length : Rat) * keyMassLimit := by
  let fitsRow := fun bits ω => d.law.support ω ∧ ReplayInput.Same (initialBits (d.publicInput ω)) bits
  obtain ⟨fallback, existsRow⟩ := d.law.exists_support
  let representative := fun bits => if yes : ∃ ω, fitsRow bits ω then Classical.choose yes else fallback
  have supported (bits : Bits) : d.law.support (representative bits) := by
    unfold representative
    split
    · rename_i yes
      exact (Classical.choose_spec yes).1
    · assumption
  let key := fun bits => Classical.choose (rand.target (representative bits) (supported bits))
  have bound := rand.dictionary_bound (xs.map key)
  rw [List.length_map] at bound
  refine Rat.le_trans ?_ bound
  have cover (ω : Ω) (hw : d.law.support ω) (_ : ¬ False)
      (mem : ∃ bits ∈ xs, ReplayInput.Same (initialBits (d.publicInput ω)) bits) :
      ∃ k ∈ xs.map key, ServiceKeyPresent (d.publicInput ω) k := by
    obtain ⟨bits, inside, same⟩ := mem
    have yes : ∃ v, fitsRow bits v := ⟨ω, hw, same⟩
    have witness : fitsRow bits (representative bits) := by
      rw [show representative bits = Classical.choose yes by simp only [representative, dite_eq_left yes]]
      exact Classical.choose_spec yes
    have eq := input_eq reg hw witness.1 (fun i => (same i).trans (witness.2 i).symm)
    refine ⟨key bits, List.mem_map.mpr ⟨bits, inside, rfl⟩, ?_⟩
    rw [eq]
    obtain ⟨grant, lookup, _, k, _⟩ :=
      Classical.choose_spec (rand.target (representative bits) (supported bits))
    exact ⟨grant, lookup, k⟩
  simpa only [d.law.probability_false, Rat.add_zero] using
    d.law.probability_le_add (Bad := fun _ => False) cover

/-- In particular, exact membership in a list of preselected public
signature inputs costs at most the key mass ceiling per row. -/
public theorem inputs_mass (reg : Registered d en) (rand : RandomizedEnrollment d en)
    (xs : List Bits) :
    d.law.probability (fun ω => initialBits (d.publicInput ω) ∈ xs) ≤
      (xs.length : Rat) * keyMassLimit := by
  refine Rat.le_trans ?_ (wires_mass reg rand xs)
  have cover := d.law.probability_le_add
    (P := fun ω => initialBits (d.publicInput ω) ∈ xs)
    (Q := fun ω => ∃ bits ∈ xs, ReplayInput.Same (initialBits (d.publicInput ω)) bits)
    (Bad := fun _ => False) (fun _ _ _ hit => ⟨_, hit, fun _ => rfl⟩)
  rwa [d.law.probability_false, Rat.add_zero] at cover

end TlsAuthentication.Foundations.Signatures
