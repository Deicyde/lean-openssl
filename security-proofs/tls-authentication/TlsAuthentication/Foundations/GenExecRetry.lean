module

public import TlsAuthentication.Foundations.GenExecGroups
public import TlsAuthentication.Foundations.OfferNegotiation
import all TlsAuthentication.Foundations.HelloDemand
import all TlsAuthentication.CertificateEvent
import all tls.Config
import all tls.Messages.ClientHello
import all tls.Messages.KeyExchange
import all tls.Messages.HelloChecks
import all tls.Messages.Extensions
import all tls.Messages.Session
import all tls.ClientComp
import all tls.Wire
import all tls.Wire.Presentation

/-! # The retry draw schedule is fixed by the client configuration

The initial offer contains at least one share. With two supported groups,
at most one advertised group lacks a share, even if the configured lists
contain duplicates. A validated retry asking for fresh draws must name
that group.
-/

namespace TlsAuthentication.Foundations.Generator.Machine
open Targets Composition Experiment Spec.TlsConn Spec.TlsClient Recorder.Progress
open Spec.Tlsext Spec.Tlsext.Presentation

variable {cfg : Config} {first : Hello} {hrr : Incoming} {retry : ServerHello}
  {t tail : Trace} {b : Wire} {out : Bytes} {g h : NamedGroup}

@[expose] public def retryGroup (cfg : Config) : Option NamedGroup :=
  cfg.groups.find? fun g => decide (g ∉ cfg.keyShareGroups)

@[expose] public def retrySchedule (cfg : Config) : List Request :=
  ((retryGroup cfg).map shareRequests).getD []

public theorem unique_missing (hg : g ∈ cfg.groups) (ng : g ∉ cfg.keyShareGroups)
    (hh : h ∈ cfg.groups) (nh : h ∉ cfg.keyShareGroups) : g = h := by
  obtain ⟨k,hk⟩ := List.exists_mem_of_ne_nil _ cfg.keyShareGroups_sublist.1
  have sk := cfg.groups_supported.2 (cfg.keyShareGroups_sublist.2.subset hk)
  have sg := cfg.groups_supported.2 hg
  have sh := cfg.groups_supported.2 hh
  simp only [supportedGroups,List.mem_cons,List.not_mem_nil,or_false] at sk sg sh
  rcases sk with rfl | rfl <;> rcases sg with rfl | rfl <;> rcases sh with rfl | rfl <;>
    first | rfl | exact (ng hk).elim | exact (nh hk).elim

public theorem retry_group_iff :
    retryGroup cfg = some g ↔ g ∈ cfg.groups ∧ g ∉ cfg.keyShareGroups := by
  unfold retryGroup
  constructor
  · intro found
    have skip := List.find?_some found
    exact ⟨List.mem_of_find?_eq_some found,of_decide_eq_true skip⟩
  · rintro ⟨hg,ng⟩
    cases found : cfg.groups.find? (fun k => decide (k ∉ cfg.keyShareGroups)) with
    | none => exact ((List.find?_eq_none.mp found) g hg (decide_eq_true ng)).elim
    | some k =>
      have skip := List.find?_some found
      exact congrArg some (unique_missing (List.mem_of_find?_eq_some found)
        (of_decide_eq_true skip) hg ng)

private theorem retry_valid (read : readHelloRetryRequest first hrr = .ok (some retry)) :
    helloRetryRequestIsValid first.first retry = true := by
  unfold readHelloRetryRequest at read
  dsimp only at read
  split at read
  case' h_2 => cases read
  split at read
  case' isFalse => cases read
  split at read
  case' h_2 => cases read
  split at read
  · obtain ⟨_,_,read⟩ := bind_ok read
    obtain ⟨_,_,read⟩ := bind_ok read
    cases read
  rename_i ok
  cases read
  simp only [Bool.not_eq_true,Bool.or_eq_false_iff,Bool.not_eq_false'] at ok
  exact ok.2

public theorem retry_checked (built : Runs (buildClientHello cfg) t (first,out) tail)
    (read : readHelloRetryRequest first hrr = .ok (some retry))
    (extra : retryRequests cfg first retry ≠ []) :
    ∃ g, (extensionData retry.extensions.items ExtensionType.key_share).bind
          (Codec.decodeExact (α := NamedGroup)) = some g ∧
      g ∈ supportedGroups ∧ g ∈ cfg.groups ∧ g ∉ cfg.keyShareGroups ∧
      retryRequests cfg first retry = shareRequests g := by
  obtain ⟨groups,shares⟩ := first_groups built
  have valid := retry_valid read
  unfold helloRetryRequestIsValid at valid
  dsimp only at valid
  have check := (Bool.and_eq_true_iff.mp valid).2
  unfold retryRequests at extra ⊢
  cases found : extensionData retry.extensions.items ExtensionType.key_share with
  | none => rw [found] at extra; exact (extra rfl).elim
  | some bytes =>
    rw [found] at check extra
    cases dec : Codec.decodeExact (α := NamedGroup) bytes with
    | none => simp [dec] at extra
    | some g =>
      simp only [dec,Option.any_some,decide_eq_true_eq] at check
      have member : g ∈ cfg.groups := groups ▸ check.1.1
      refine ⟨g,dec,cfg.groups_supported.2 member,member,?_,?_⟩
      · rw [← shares]
        intro present
        obtain ⟨s,hs,eq⟩ := List.mem_map.mp present
        exact check.2 s hs eq
      · simp [dec]

public theorem retry_schedule (built : Runs (buildClientHello cfg) t (first,out) tail)
    (read : readHelloRetryRequest first hrr = .ok (some retry))
    (extra : retryRequests cfg first retry ≠ []) :
    retryRequests cfg first retry = retrySchedule cfg := by
  obtain ⟨g,_,_,hg,ng,eq⟩ := retry_checked built read extra
  rw [eq,retrySchedule,retry_group_iff.mpr ⟨hg,ng⟩]
  rfl

public theorem new_share (fresh : NewShare cfg b t) :
    ∃ g, retryGroup cfg = some g ∧ g ∈ supportedGroups ∧ g ∈ cfg.groups ∧
      g ∉ cfg.keyShareGroups ∧ retrySchedule cfg = shareRequests g := by
  obtain ⟨_,_,_,_,_,_,built,read,extra⟩ := fresh
  obtain ⟨g,_,sg,hg,ng,_⟩ := retry_checked built read extra
  have eq := retry_group_iff.mpr ⟨hg,ng⟩
  refine ⟨g,eq,sg,hg,ng,?_⟩
  rw [retrySchedule,eq]
  rfl

public theorem no_new_share (all : cfg.groups ⊆ cfg.keyShareGroups) :
    ¬ NewShare cfg b t := by
  intro fresh
  obtain ⟨_,_,_,hg,ng,_⟩ := new_share fresh
  exact ng (all hg)

public theorem retry_schedule_fixed {Ω S : Type} {d : Deployment Ω S} {en : Enrollment Ω}
    (fixed : RandomizedEnrollment d en) {u v : Ω} (hu : d.law.support u) (hv : d.law.support v) :
    retrySchedule (d.publicInput u).cfg = retrySchedule (d.publicInput v).cfg := by
  obtain ⟨_,eq⟩ := fixed.profile
  have same := (eq _ hu).trans (eq _ hv).symm
  have groups : (d.publicInput u).cfg.groups = (d.publicInput v).cfg.groups :=
    congrArg EnrollmentProfile.groups same
  have shares : (d.publicInput u).cfg.keyShareGroups = (d.publicInput v).cfg.keyShareGroups :=
    congrArg EnrollmentProfile.keyShareGroups same
  simp only [retrySchedule,retryGroup,groups,shares]

end TlsAuthentication.Foundations.Generator.Machine
