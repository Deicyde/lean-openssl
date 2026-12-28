module

public import TlsAuthentication.Foundations.ReplayInputBits

/-!
# Reconstruction of the client's public initialization from its bit prefix

The directory stores a certificate index in place of each key. Published
handles bind the omitted key to a deterministic decoding of that index.
-/

namespace TlsAuthentication.Foundations.ReplayInput
open Targets Targets.Circuit

private def grantRow (g : Grant) : Bytes × Nat × Nat × Nat :=
  (g.name, g.certificateIndex, g.start, g.stop)

private def lookup (certs : List Bytes) (i : Nat) : Option Key := do
  let raw ← certs[i]?
  let cert ← Spec.X509.decode raw
  Spec.Keys.publicKey cert.tbsCertificate.subjectPublicKeyInfo

private theorem grants {certs : List Bytes} {xs ys : List Grant}
    (hx : ∀ g ∈ xs, lookup certs g.certificateIndex = some g.key)
    (hy : ∀ g ∈ ys, lookup certs g.certificateIndex = some g.key)
    (rowsEq : xs.map grantRow = ys.map grantRow) : xs = ys := by
  induction xs generalizing ys with
  | nil => simpa using rowsEq.symm
  | cons x xs ih =>
    cases ys with
    | nil => simp at rowsEq
    | cons y ys =>
      obtain ⟨head, tail⟩ := List.cons.inj rowsEq
      have rest := ih (fun g hg => hx g (List.mem_cons_of_mem _ hg))
        (fun g hg => hy g (List.mem_cons_of_mem _ hg)) tail
      have same : x = y := by
        have a := hx x List.mem_cons_self
        have b := hy y List.mem_cons_self
        simp only [grantRow, Prod.mk.injEq] at head
        obtain ⟨name, index, start, stop⟩ := head
        rw [index, b] at a
        have key := (Option.some.inj a).symm
        cases x
        cases y
        exact (Grant.mk.injEq ..).mpr ⟨name, key, index, start, stop⟩
      rw [same, rest]

private theorem cfg_ext {p q : Spec.TlsConn.Config}
    (host : p.host = q.host) (groups : p.groups = q.groups)
    (shares : p.keyShareGroups = q.keyShareGroups)
    (sign : p.signatureAlgorithms = q.signatureAlgorithms) (anchors : p.anchors = q.anchors) :
    p = q := by
  cases p
  cases q
  exact (Spec.TlsConn.Config.mk.injEq ..).mpr ⟨groups, shares, sign, anchors, host⟩

private theorem initial {p q : PublicInput} {a b : Bits}
    (ip : ∀ g ∈ p.directory, lookup p.publicCertificates g.certificateIndex = some g.key)
    (iq : ∀ g ∈ q.directory, lookup q.publicCertificates g.certificateIndex = some g.key)
    (h : Same (initialBits p ++ a) (initialBits q ++ b)) :
    p = q ∧ Same a b := by
  simp only [initialBits, List.append_assoc] at h
  obtain ⟨host, h⟩ := octetList h
  obtain ⟨groups, h⟩ := vector word h
  obtain ⟨shares, h⟩ := vector word h
  obtain ⟨sign, h⟩ := vector word h
  obtain ⟨anchors, h⟩ := vector octetList h
  obtain ⟨epoch, h⟩ := nat h
  obtain ⟨certs, h⟩ := vector octetList h
  have cfg := cfg_ext host groups shares sign anchors
  obtain ⟨row, tail⟩ := rows (l := grantRow) (m := grantRow)
    (pair octetList (pair nat (pair nat nat))) h
  rw [certs] at ip
  have dir := grants ip iq row
  refine ⟨?_, tail⟩
  cases p
  cases q
  exact (PublicInput.mk.injEq ..).mpr ⟨cfg, epoch, dir, certs⟩

variable {Ω S A : Type} {g : Game Ω S A} {u v : Ω}

private theorem indexed (pub : g.Published) (hu : g.law.support u) :
    ∀ x ∈ (g.publicInput u).directory,
      lookup (g.publicInput u).publicCertificates x.certificateIndex = some x.key := by
  intro x hx
  obtain ⟨raw, cert, pos, dec, key⟩ := (pub u hu).1 x hx
  simp [lookup, pos, dec, key]

/-- The actual public initialization and the observation of any suffix
are determined on the supported samples of a published experiment. -/
public theorem public_prefix (pub : g.Published) (hu : g.law.support u) (hv : g.law.support v)
    {a b : Bits}
    (h : Same (initialBits (g.publicInput u) ++ a) (initialBits (g.publicInput v) ++ b)) :
    g.publicInput u = g.publicInput v ∧ Same a b :=
  initial (indexed pub hu) (indexed pub hv) h

end TlsAuthentication.Foundations.ReplayInput
