module

public import TlsAuthentication.Foundations.PathLedger
public import TlsAuthentication.Foundations.Enrollment
import all TlsAuthentication.Foundations.PathLedger
import all TlsAuthentication.Foundations.PKI
import all CertChain
import all Extensions
import all PathBuilding
import all X509
import all Signature
import all PublicKey
import all tls.CertificatePolicy

/-!
# The first edge whose parent uses a registered issuer key

The search uses public keys only. No signature oracle, freshness test,
issuance history, grant lookup or accepted leaf key is an input to it.
It also works when a path certificate has a different SubjectPublicKeyInfo
encoding of the same key as a registered issuer.
-/

namespace TlsAuthentication.Foundations.Authority.Cut
open Spec.X509 Spec.CertChain Targets

deriving instance DecidableEq for Spec.Keys.PublicKey

@[expose] public def Inventory (ca : Authority) (c : Certificate) : Prop :=
  ∃ e ∈ ca.issued, ∃ signed, Spec.X509.decode e.child = some signed ∧
    signed.tbsCertificate = c.tbsCertificate

@[expose] public def keys (ca : Authority) : List Key :=
  ca.issuers.filterMap fun der => (Spec.X509.decode der).bind keyOf

public def recognized (ca : Authority) (c : Certificate) : Bool :=
  match keyOf c with
  | none => false
  | some k => decide (k ∈ keys ca)

public def first (ca : Authority) : List Certificate → Option (Certificate × Certificate)
  | c :: p :: rest => if recognized ca p then some (c,p) else first ca (p :: rest)
  | _ => none

public theorem recognized_iff {ca : Authority} {c : Certificate} :
    recognized ca c = true ↔ ∃ k, keyOf c = some k ∧ IssuerKeyPresent ca k := by
  have mem (k : Key) : k ∈ keys ca ↔ IssuerKeyPresent ca k := by
    simp only [keys,List.mem_filterMap,Option.bind_eq_some_iff,IssuerKeyPresent]
  unfold recognized
  cases h : keyOf c <;> simp [mem]

public theorem same_verifier {a b c : Certificate} (same : keyOf a = keyOf b) :
    AcceptsEdge a c ↔ AcceptsEdge b c := by
  unfold keyOf at same
  unfold AcceptsEdge Spec.Keys.certificateSignedBy Spec.Keys.certificateSignedByWith
  rw [same]

variable {Ω S A : Type} {g : Game Ω S A} {books : Ω → Authority} {ω : Ω}

public theorem issuer_inventory (trust : TrustPolicy g books) (hw : g.law.support ω)
    {raw : Bytes} {c : Certificate} (mem : raw ∈ (books ω).issuers)
    (dec : Spec.X509.decode raw = some c) : Inventory (books ω) c := by
  obtain ⟨_,self,registry,_⟩ := trust ω hw
  have known := (registry raw mem).1
  cases known with
  | root h =>
    obtain ⟨e,he,_,eq⟩ := self _ h
    exact ⟨e,he,c,eq.symm ▸ dec,rfl⟩
  | delegate h _ _ => exact ⟨_,h,c,dec,rfl⟩

private theorem inventory_recognized (trust : TrustPolicy g books) (hw : g.law.support ω)
    {c : Certificate} (eligible : caForm c ≠ none) (old : Inventory (books ω) c) :
    recognized (books ω) c = true := by
  obtain ⟨_,_,registry,issued⟩ := trust ω hw
  obtain ⟨e,he,signed,parsed,eq⟩ := old
  obtain ⟨_,_,child,_,hchild,_,_,_,isCA,_⟩ := issued e he
  rw [parsed] at hchild
  cases hchild
  have congr := fields eq (Spec.Calendar.DateTime.ofSeconds 0)
  have reg := isCA (by rw [congr.1]; exact eligible)
  obtain ⟨_,issuer,key,hi,hk,_⟩ := registry e.child reg
  rw [parsed] at hi
  cases hi
  exact recognized_iff.mpr ⟨key,congr.2.1.symm.trans hk,e.child,reg,signed,parsed,hk⟩

public theorem first_cut (trust : TrustPolicy g books) (hw : g.law.support ω)
    {c : Certificate} {cs : List Certificate} (unknown : ¬ Inventory (books ω) c)
    (terminal : ∃ a ∈ (books ω).roots.filterMap Spec.X509.decode, (c :: cs).getLast? = some a)
    (eligible : ∀ x ∈ cs, caForm x ≠ none) :
    ∃ child parent, first (books ω) (c :: cs) = some (child,parent) ∧
      (child,parent) ∈ issuedBy (c :: cs) ∧ child ∈ c :: cs ∧
      recognized (books ω) parent = true ∧ ¬ Inventory (books ω) child ∧
      (child = c ∨ recognized (books ω) child = false) := by
  induction cs generalizing c with
  | nil =>
    obtain ⟨a,mem,last⟩ := terminal
    have eq : c = a := Option.some.inj last
    obtain ⟨raw,h,dec⟩ := List.mem_filterMap.mp mem
    exact (unknown (issuer_inventory trust hw (List.mem_append_left _ h) (eq.symm ▸ dec))).elim
  | cons p rest ih =>
    by_cases yes : recognized (books ω) p = true
    · exact ⟨c,p,by rw [first,ite_eq_left yes],.head _,.head _,yes,unknown,.inl rfl⟩
    have notOld : ¬ Inventory (books ω) p := fun old =>
      yes (inventory_recognized trust hw (eligible _ (.head _)) old)
    obtain ⟨child,parent,cut,edge,inside,reg,new,which⟩ :=
      ih notOld terminal (fun x h => eligible x (.tail _ h))
    refine ⟨child,parent,by rw [first,ite_eq_right yes,cut],.tail _ edge,.tail _ inside,reg,new,
      .inr ?_⟩
    rcases which with rfl | missing
    · exact Bool.eq_false_iff.mpr yes
    · exact missing

end TlsAuthentication.Foundations.Authority.Cut
