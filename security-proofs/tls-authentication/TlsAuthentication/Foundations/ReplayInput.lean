module

public import TlsAuthentication.Foundations.ReplayInputPublic
import all TlsAuthentication.Foundations.PKI
import all TlsAuthentication.Foundations.ReplayInputBits

/-!
# Replay of enrollment data from the authority player's input

An arbitrary suffix is allowed. Enrollment sampling and independence are
not needed for the public input or credential map. For the CA book, the
fixed profile supplies approval names and revocation times omitted by the
wire representation. Neither conclusion reconstructs the enrollment seed.
-/

namespace TlsAuthentication.Foundations
open Targets Targets.Circuit

variable {Ω S : Type} {d : Deployment Ω S} {en : Enrollment Ω} {u v : Ω}

namespace ReplayInput

private def visible (ca : Authority) :=
  (ca.roots, ca.intermediates, ca.issued.map (fun op => (op.issuer, op.child)))

private theorem book {x y : Authority} {a b : Bits}
    (h : Same (x.publicBits ++ a) (y.publicBits ++ b)) :
    visible x = visible y ∧ Same a b := by
  simp only [Authority.publicBits, List.append_assoc] at h
  obtain ⟨roots, h⟩ := vector octetList h
  obtain ⟨issuers, h⟩ := vector octetList h
  obtain ⟨issued, tail⟩ := rows (l := fun op : Issuance => (op.issuer, op.child))
    (m := fun op : Issuance => (op.issuer, op.child)) (pair octetList octetList) h
  exact ⟨Prod.ext roots (Prod.ext issuers issued), tail⟩

private theorem credentials {xs : List Grant} {f g : Key → Option Bytes}
    (hf : ∀ k secret, f k = some secret → ∃ x ∈ xs, x.key = k)
    (hg : ∀ k secret, g k = some secret → ∃ x ∈ xs, x.key = k)
    (equal : xs.map (fun x => f x.key) = xs.map (fun x => g x.key)) : f = g := by
  have covered (k : Key) (h : ∃ x ∈ xs, x.key = k) : f k = g k := by
    obtain ⟨x, hx, rfl⟩ := h
    exact List.map_inj_left.mp equal x hx
  funext k
  cases a : f k with
  | some bs => exact a.symm.trans (covered k (hf k bs a))
  | none =>
    cases b : g k with
    | none => rfl
    | some bs => exact (a.symm.trans (covered k (hg k bs b))).trans b

private theorem read_all (reg : Registered d en) (hu : d.law.support u) (hv : d.law.support v)
    {a b : Bits}
    (same : Same (authorityInput d.game en.book u ++ a) (authorityInput d.game en.book v ++ b)) :
    d.publicInput u = d.publicInput v ∧ visible (en.book u) = visible (en.book v) ∧
    d.server.credential (d.initial u) = d.server.credential (d.initial v) ∧ Same a b := by
  simp only [authorityInput, List.append_assoc] at same
  obtain ⟨pub, same⟩ := public_prefix reg.handles hu hv same
  obtain ⟨ca, same⟩ := book same
  have decoded :
      (d.game.publicInput u).directory.map (fun x => d.game.server.credential (d.game.initial u) x.key) =
      (d.game.publicInput v).directory.map (fun x => d.game.server.credential (d.game.initial v) x.key) ∧
      Same a b := by
    apply rows (option octetList)
    refine Eq.mp ?_ same
    congr 4 <;> funext x
    · cases d.game.server.credential (d.game.initial u) x.key <;> rfl
    · cases d.game.server.credential (d.game.initial v) x.key <;> rfl
  obtain ⟨keys, tail⟩ := decoded
  have hu' := (reg.handles u hu).2
  rw [pub] at keys hu'
  exact ⟨pub, ca, credentials hu' (reg.handles v hv).2 keys, tail⟩

private theorem issuance_eq {xs ys : List Issuance}
    (certs : xs.map (fun op => (op.issuer, op.child)) = ys.map (fun op => (op.issuer, op.child)))
    (policyRows : xs.map (fun op => (op.names, op.revokedAt)) = ys.map (fun op => (op.names, op.revokedAt))) :
    xs = ys := by
  induction xs generalizing ys with
  | nil => simpa using certs.symm
  | cons x xs ih =>
    cases ys with
    | nil => simp at certs
    | cons y ys =>
      obtain ⟨head, tail⟩ := List.cons.inj certs
      obtain ⟨policy, rest⟩ := List.cons.inj policyRows
      have hd : x = y := by
        obtain ⟨issuer, child⟩ := Prod.mk.inj head
        obtain ⟨names, time⟩ := Prod.mk.inj policy
        cases x
        cases y
        exact (Issuance.mk.injEq ..).mpr ⟨issuer, child, names, time⟩
      rw [hd, ih tail rest]

private theorem complete {x y : Authority} (eq : visible x = visible y)
    (policyRows : x.issued.map (fun op => (op.names, op.revokedAt)) =
      y.issued.map (fun op => (op.names, op.revokedAt))) : x = y := by
  simp only [visible, Prod.mk.injEq] at eq
  obtain ⟨roots, issuers, issued⟩ := eq
  have all := issuance_eq issued policyRows
  cases x
  cases y
  exact (Authority.mk.injEq ..).mpr ⟨roots, issuers, all⟩

end ReplayInput

open ReplayInput

/-- The authority input is a prefix code for the original public input
and credential map on supported samples. The suffix may vary. -/
public theorem Registered.replay_prefix (reg : Registered d en)
    (hu : d.law.support u) (hv : d.law.support v) {a b : Bits}
    (same : Same (authorityInput d.game en.book u ++ a) (authorityInput d.game en.book v ++ b)) :
    d.publicInput u = d.publicInput v ∧
      d.server.credential (d.initial u) = d.server.credential (d.initial v) ∧ Same a b := by
  obtain ⟨pub, _, keys, tail⟩ := read_all reg hu hv same
  exact ⟨pub, keys, tail⟩

/-- Public state and every credential, including absent keys, agree under
wire equality. No auxiliary enrollment-profile equality is needed. -/
public theorem Registered.replay_input (reg : Registered d en)
    (hu : d.law.support u) (hv : d.law.support v)
    (same : ∀ i, wire (authorityInput d.game en.book u) i =
      wire (authorityInput d.game en.book v) i) :
    d.publicInput u = d.publicInput v ∧
      d.server.credential (d.initial u) = d.server.credential (d.initial v) := by
  obtain ⟨pub, keys, _⟩ := reg.replay_prefix hu hv (a := []) (b := [])
    (by simpa only [List.append_nil] using (show Same _ _ from same))
  exact ⟨pub, keys⟩

/-- The public issuer vectors disclose only certificate bytes. Their
missing approval metadata are fixed across support by the enrollment profile. -/
public theorem Registered.replay_book (reg : Registered d en) (enrollment : RandomizedEnrollment d en)
    (hu : d.law.support u) (hv : d.law.support v)
    (same : ∀ i, wire (authorityInput d.game en.book u) i =
      wire (authorityInput d.game en.book v) i) : en.book u = en.book v := by
  obtain ⟨_, ca, _⟩ := read_all reg hu hv (a := []) (b := [])
    (by simpa only [List.append_nil] using (show Same _ _ from same))
  obtain ⟨_, profile⟩ := enrollment.profile
  exact complete ca (congrArg EnrollmentProfile.approvals ((profile u hu).trans (profile v hv).symm))

end TlsAuthentication.Foundations
