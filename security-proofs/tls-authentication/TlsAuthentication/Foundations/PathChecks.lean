module

public import TlsAuthentication.Foundations.PathAlias
import CertChainTheorems
import all TlsAuthentication.Certificate
import all tls.CertificatePolicy
import all tls.ClientComp
import all CertChain
import all Extensions
import all PathBuilding
import all X509
import all Signature
import all tls.Messages.Authentication

namespace TlsAuthentication.Foundations.Authority
open Spec.X509 Spec.CertChain Targets
open Spec.TlsClient (serverCertificatePath serverPurpose clientChecks presentedIdentifiers)

/-! # Recovering the checks used by a successful draw-aware path validation -/

private theorem tail_ca {chain : List Certificate}
    (ok : checkExtensions serverPurpose chain = none) :
    ∀ c ∈ chain.tail, caForm c ≠ none := by
  cases chain with
  | nil => simp
  | cons leaf tail =>
    intro c mem bad
    obtain ⟨i, h, rfl⟩ := List.mem_iff_getElem.mp (show c ∈ tail from mem)
    have hx : (tail[i], i+1) ∈ (leaf :: tail).zipIdx := by
      have hlen : i+1 < (leaf :: tail).zipIdx.length := by simp [h]
      simpa [Nat.add_comm] using List.getElem_mem hlen
    unfold checkExtensions at ok
    have eq := List.findSome?_eq_none_iff.mp ok _ hx
    dsimp only at eq
    split at eq
    · contradiction
    · rw [ite_eq_left ⟨Nat.zero_lt_succ _, Or.inl bad⟩] at eq
      contradiction

variable {now : Spec.Calendar.DateTime} {ref : Spec.CertMatch.ReferenceIdentifier}
  {chain sent anchors : List Certificate} {leaf : Certificate} {xs ys : Trace}

private theorem validated {chain : List Certificate}
    (ok : Runs (validatePath pathDraws serverPurpose (clientChecks ref) now chain)
      xs none ys) :
    checkExtensions serverPurpose chain = none ∧ clientChecks ref chain = none ∧
      (validityFailure now <$> chain.getLast?).join = none := by
  unfold validatePath at ok
  split at ok
  · cases ok
  rename_i both
  obtain ⟨result, _, signatures, follow⟩ := Runs.bind_iff.mp ok
  cases result with
  | some _ => cases follow
  | none =>
    unfold checkSignaturesAndTimes at signatures
    split at signatures
    · cases signatures
    rename_i dates
    cases ext : checkExtensions serverPurpose chain with
    | some _ => rw [ext] at both; contradiction
    | none =>
      rw [ext] at both
      exact ⟨rfl, both, dates⟩

/-- Every non-leaf in the built chain passed the client's CA test. Both
the end-entity and the trust anchor are in date at the validation time. -/
public theorem path_checks
    (ok : Runs (serverCertificatePath pathDraws anchors sent leaf now ref) xs (.ok chain) ys) :
    buildPath now anchors sent leaf = some chain ∧
    (∀ c ∈ chain.tail, caForm c ≠ none) ∧
    (validityFailure now <$> chain.getLast?).join = none ∧
    Spec.CertMatch.checkServiceIdentity (presentedIdentifiers leaf) ref = true := by
  unfold serverCertificatePath at ok
  split at ok
  · cases ok
  cases built : buildPathWithDraws now anchors sent leaf with
  | mk path draws =>
    rw [built] at ok
    obtain ⟨_, _, _, afterDraws⟩ := Runs.bind_iff.mp ok
    cases path with
    | none => cases afterDraws
    | some candidate =>
      obtain ⟨result, _, checks, out⟩ := Runs.bind_iff.mp afterDraws
      cases result with
      | some _ => cases out
      | none =>
        have eq : Except.ok candidate = (Except.ok chain :
            Except Failure (List Certificate)) := (Runs.pure_iff.mp out).1
        cases eq
        have pathOk : buildPath now anchors sent leaf = some chain := by
          rw [buildPath, built]
        obtain ⟨ext, client, dates⟩ := validated checks
        refine ⟨pathOk, tail_ca ext, dates, ?_⟩
        have head := (buildPath_eq_some pathOk).1
        unfold clientChecks at client
        rw [head] at client
        split at client
        · contradiction
        · split at client
          · assumption
          · contradiction

end TlsAuthentication.Foundations.Authority
