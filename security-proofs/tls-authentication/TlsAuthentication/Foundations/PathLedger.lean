module

public import TlsAuthentication.Foundations.PathSource
public import TlsAuthentication.Foundations.PathIndex
public import TlsAuthentication.Foundations.PathChecks
import CertChainTheorems
import all CertChain
import all Extensions
import all PathBuilding
import all X509
import all tls.CertificatePolicy
import all TlsAuthentication.Foundations.PKI

/-!
# From a validated path to the CA ledger

Work backwards from the selected trust anchor. A previously issued TBS can
have a different outer encoding on the wire. In that case the registered
issuer's key and all policy fields still agree. Any unissued TBS on a
checked edge gives a witness in the original Certificate message.
-/

namespace TlsAuthentication.Foundations.Authority
open Spec.X509 Spec.CertChain Targets

private theorem fields {a b : Certificate} (eq : a.tbsCertificate = b.tbsCertificate)
    (now : Spec.Calendar.DateTime) :
    caForm a = caForm b ∧ keyOf a = keyOf b ∧ validityFailure now a = validityFailure now b ∧
    Spec.TlsClient.presentedIdentifiers a = Spec.TlsClient.presentedIdentifiers b := by
  cases a
  cases b
  dsimp only at eq
  cases eq
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- An offset identifies the three-byte length field, not an encoding
reconstructed from the parsed certificate. -/
@[expose] public def AtOffset (body raw : Bytes) : Prop :=
  raw <:+: body ∧ ∃ i, i < body.length ∧ candidateAt body i = raw

private def Known (ca : Authority) (c : Certificate) : Prop :=
  ∃ e ∈ ca.issued, ∃ signed, Spec.X509.decode e.child = some signed ∧
    signed.tbsCertificate = c.tbsCertificate

variable {Ω S A : Type} {g : Game Ω S A} {books : Ω → Authority} {ω : Ω}

private theorem backwards (trust : TrustPolicy g books) (support : g.law.support ω)
    (canonical : (books ω).Canonical) {body : Bytes}
    (safe : ∀ raw, AtOffset body raw → ¬ (books ω).Forgery raw)
    {now : Spec.Calendar.DateTime} {c : Certificate} {cs : List Certificate}
    (terminal : ∃ a ∈ (books ω).roots.filterMap Spec.X509.decode, (c :: cs).getLast? = some a)
    (eligible : ∀ x ∈ cs, caForm x ≠ none)
    (source : ∀ x ∈ c :: cs, x ∈ (books ω).roots.filterMap Spec.X509.decode ∨
      ∃ raw, Spec.X509.decode raw = some x ∧ AtOffset body raw)
    (checks : ∀ x y, (x,y) ∈ issuedBy (c :: cs) →
      x.algorithmsMatch = true ∧ validityFailure now x = none ∧ AcceptsEdge y x) :
    Known (books ω) c := by
  obtain ⟨_, self, registered, issued⟩ := trust ω support
  have root (x : Certificate) (hx : x ∈ (books ω).roots.filterMap Spec.X509.decode) :
      Known (books ω) x := by
    obtain ⟨raw, mem, dec⟩ := List.mem_filterMap.mp hx
    obtain ⟨e, he, _, eq⟩ := self raw mem
    exact ⟨e, he, x, eq.symm ▸ dec, rfl⟩
  induction cs generalizing c with
  | nil =>
    obtain ⟨a, mem, last⟩ := terminal
    have eq : c = a := Option.some.inj last
    exact root c (eq.symm ▸ mem)
  | cons parent rest ih =>
    rcases source c (by simp) with hc | ⟨raw, dec, inside⟩
    · exact root c hc
    have known := ih (c := parent) terminal
      (fun x h => eligible x (.tail _ h)) (fun x h => source x (.tail _ h))
      (fun x y h => checks x y (.tail _ h))
    obtain ⟨e, he, signed, parsed, eq⟩ := known
    obtain ⟨_, _, child, _, hchild, _, _, _, isCA, _⟩ := issued e he
    rw [parsed] at hchild
    cases hchild
    have reg := isCA (by rw [(fields eq now).1]; exact eligible parent (by simp))
    obtain ⟨_, issuer, key, hi, hk, _⟩ := registered e.child reg
    rw [parsed] at hi
    cases hi
    obtain ⟨alg, _, edge⟩ := checks c parent (.head _)
    have accept : AcceptsEdge signed c := by
      unfold AcceptsEdge at *
      rw [eq]
      exact edge
    by_cases old : (books ω).Signed key c.tbsOctets
    · obtain ⟨op, hop, _, copy, _, _, hcopy, same⟩ := old
      exact ⟨op, hop, copy, hcopy, tbs_eq (canonical op hop copy hcopy) dec same⟩
    · exact (safe raw inside ⟨e.child, reg, signed, key, c, parsed, hk, dec,
        alg, accept, old⟩).elim

/-- A pointwise statement about the actual decoded bytes. It does not
presuppose an efficient algorithm for finding the unissued certificate. -/
public theorem authorized_or_forgery
    (trust : TrustPolicy g books) (support : g.law.support ω)
    (canonical : (books ω).Canonical)
    {s : Spec.TlsConn.Session} {msg : Spec.Tlsext.Handshake} {key : Key} {xs ys : Trace}
    (ok : CertificateAccepted (g.publicInput ω).cfg (g.publicInput ω).epoch s msg key xs ys) :
    (g.publicInput ω).Allows (g.publicInput ω).cfg.host key ∨
      ∃ raw, AtOffset msg.body.items raw ∧ (books ω).Forgery raw := by
  by_cases safe : ∃ raw, AtOffset msg.body.items raw ∧ (books ω).Forgery raw
  · exact .inr safe
  left
  obtain ⟨leaf, others, chain, parsed, keyEq, path⟩ := ok
  obtain ⟨built, eligible, lastDate, matched⟩ := path_checks path
  obtain ⟨head, _, terminal⟩ := buildPath_eq_some built
  obtain ⟨rest, rfl⟩ := List.head?_eq_some_iff.mp head
  have checks := accepts_of_path path
  have date : validityFailure (Spec.Calendar.DateTime.ofSeconds (g.publicInput ω).epoch)
      leaf = none := by
    cases rest with
    | nil => exact lastDate
    | cons y ys => exact (checks leaf y (.head _)).2.1
  obtain ⟨roots, _, _, issued⟩ := trust ω support
  rw [roots] at terminal
  have known := backwards trust support canonical
    (body := msg.body.items) (fun raw hr hf => safe ⟨raw, hr, hf⟩)
    terminal eligible (fun x hx => (path_source built x hx).imp
      (by rw [roots]; exact id) (by
        intro mem
        obtain ⟨i, lt, dec, inside⟩ := certificate_index parsed x mem
        exact ⟨_, dec, inside, i, lt, rfl⟩)) checks
  obtain ⟨e, he, signed, dec, eq⟩ := known
  obtain ⟨_, _, child, _, hchild, _, _, _, _, scope⟩ := issued e he
  rw [dec] at hchild
  cases hchild
  obtain ⟨_, sameKey, sameDate, sameNames⟩ :=
    fields eq (Spec.Calendar.DateTime.ofSeconds (g.publicInput ω).epoch)
  have grant := scope (sameDate.trans date)
  obtain ⟨k, hk, allow⟩ := grant.1 _ (grant.2.1 (by rw [sameNames]; exact matched))
  have ek : k = key := Option.some.inj (hk.symm.trans (sameKey.trans keyEq))
  exact ek ▸ allow

end TlsAuthentication.Foundations.Authority
