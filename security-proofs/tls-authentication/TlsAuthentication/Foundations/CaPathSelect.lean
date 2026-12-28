module

public import TlsAuthentication.Foundations.CaPathCut
public import TlsAuthentication.Foundations.CaPathScan
import all TlsAuthentication.Foundations.PathLedger
import all TlsAuthentication.Foundations.PKI
import CertChainTheorems
import all CertChain
import all Extensions
import all PathBuilding
import all X509
import all tls.CertificatePolicy

/-!
# One certificate from a successful path, independent of byte offsets

The selector reads the received entries and rebuilds the path. Its only
inputs are the authority inventory, validation time and plaintext body.
It never evaluates the predicates Signed, Forgery, Allows or Inventory.
-/

namespace TlsAuthentication.Foundations.Authority.Cut
open Targets Spec.X509 Spec.CertChain

private def original (c : Certificate) : List Row → Bytes
  | [] => []
  | (d,raw) :: rows => if d = c then raw else original c rows

private theorem original_mem {c : Certificate} {rows : List Row}
    (h : c ∈ rows.map Prod.fst) : (c,original c rows) ∈ rows := by
  induction rows with
  | nil => cases h
  | cons p rows ih =>
    obtain ⟨d,raw⟩ := p
    rw [original]
    split
    · rename_i eq
      subst d
      exact .head _
    · rename_i ne
      rcases List.mem_cons.mp h with eq | h
      · exact (ne eq.symm).elim
      · exact .tail _ (ih h)

public def select (ca : Authority) (epoch : Nat) (body : Bytes) : Bytes :=
  let rows := scan body
  match rows.map Prod.fst with
  | [] => []
  | leaf :: sent =>
    match buildPath (Spec.Calendar.DateTime.ofSeconds epoch)
        (ca.roots.filterMap Spec.X509.decode) sent leaf with
    | none => []
    | some chain =>
      match first ca chain with
      | none => []
      | some (c,_) => original c rows

/-- Freshness at the cut is global in the ledger. A prior signature by
*any* key on the received TBS would supply the same decoded fields. -/
public theorem never_signed {ca : Authority} {c : Certificate} {raw : Bytes}
    (parsed : Spec.X509.decode raw = some c) (absent : ¬ Inventory ca c) :
    ∀ k, ¬ ca.Signed k c.tbsOctets := by
  rintro k ⟨e,he,_,copy,_,_,read,equal⟩
  exact absent ⟨e,he,copy,read,tbs_eq_of_decode read parsed equal⟩

/-- Only the issuer needs a registered key. The child may use the same
key as the issuer, a key from another certificate, or a new key. -/
public theorem forgery_under {ca : Authority} {child parent : Certificate} {raw : Bytes} {k : Key}
    (registered : IssuerKeyPresent ca k) (key : keyOf parent = some k)
    (parsed : Spec.X509.decode raw = some child) (alg : child.algorithmsMatch = true)
    (valid : AcceptsEdge parent child) (fresh : ¬ ca.Signed k child.tbsOctets) :
    ca.ForgeryUnder raw k := by
  obtain ⟨der,mem,issuer,dec,hk⟩ := registered
  exact ⟨der,mem,issuer,child,dec,hk,parsed,alg,
    (same_verifier (key.trans hk.symm)).mp valid,fresh⟩

/-- The exact same certificate signed as a root cannot be fresh under
its own issuer key. This statement does not quantify over other keys. -/
public theorem issued_not_fresh {ca : Authority} {e : Issuance} {issuer child : Certificate}
    {k : Key} (mem : e ∈ ca.issued) (read : Spec.X509.decode e.issuer = some issuer)
    (key : keyOf issuer = some k) (parsed : Spec.X509.decode e.child = some child) :
    ¬ ca.ForgeryUnder e.child k := by
  rintro ⟨_,_,_,c,_,_,other,_,_,fresh⟩
  have eq := Option.some.inj (parsed.symm.trans other)
  subst c
  exact fresh ⟨e,mem,issuer,child,read,key,parsed,rfl⟩

variable {Ω S A : Type} {g : Game Ω S A} {books : Ω → Authority} {ω : Ω}

public theorem root_not_fresh (trust : TrustPolicy g books) (hw : g.law.support ω)
    {raw : Bytes} {c : Certificate} {k : Key} (mem : raw ∈ (books ω).roots)
    (read : Spec.X509.decode raw = some c) (key : keyOf c = some k) :
    ¬ (books ω).ForgeryUnder raw k := by
  obtain ⟨e,h,issuer,child⟩ := (trust ω hw).2.1 raw mem
  rw [← child]
  exact issued_not_fresh h (issuer.symm ▸ read) key (child.symm ▸ read)

private theorem allow_issued (trust : TrustPolicy g books) (hw : g.law.support ω)
    {leaf : Certificate} {key : Key}
    (date : validityFailure (Spec.Calendar.DateTime.ofSeconds (g.publicInput ω).epoch) leaf = none)
    (matched : Spec.CertMatch.checkServiceIdentity (Spec.TlsClient.presentedIdentifiers leaf)
      (.dnsId (g.publicInput ω).cfg.host) = true) (keyEq : keyOf leaf = some key)
    (old : Inventory (books ω) leaf) :
    (g.publicInput ω).Allows (g.publicInput ω).cfg.host key := by
  obtain ⟨e,he,signed,parsed,eq⟩ := old
  obtain ⟨_,_,child,_,hchild,_,_,_,_,scope⟩ := (trust ω hw).2.2.2 e he
  rw [parsed] at hchild
  cases hchild
  obtain ⟨_,sameKey,sameDate,sameNames⟩ :=
    fields eq (Spec.Calendar.DateTime.ofSeconds (g.publicInput ω).epoch)
  have grant := scope (sameDate.trans date)
  obtain ⟨k,hk,allow⟩ := grant.1 _ (grant.2.1 (by rw [sameNames]; exact matched))
  have ek : k = key := Option.some.inj (hk.symm.trans (sameKey.trans keyEq))
  exact ek ▸ allow

/-- The received child cannot be one of the issuer certificates or any
issued child, even under another BER encoding of the same TBS fields.
For an intermediate child its decoded key is outside the issuer set. -/
@[expose] public def NewEdge (ca : Authority) (body : Bytes) (leafKey : Key) (raw : Bytes) : Prop :=
  AtOffset body raw ∧ ca.Forgery raw ∧ raw ∉ ca.issuers ∧
  (∀ e ∈ ca.issued, raw ≠ e.child) ∧
  ∃ child, Spec.X509.decode raw = some child ∧ ¬ Inventory ca child ∧
    (∀ k, ¬ ca.Signed k child.tbsOctets) ∧
    (keyOf child = some leafKey ∨ recognized ca child = false)

public theorem select_exact (trust : TrustPolicy g books) (hw : g.law.support ω)
    {s : Spec.TlsConn.Session} {msg : Spec.Tlsext.Handshake} {key : Key} {xs ys : Trace}
    (ok : CertificateAccepted (g.publicInput ω).cfg (g.publicInput ω).epoch s msg key xs ys)
    (denied : ¬ (g.publicInput ω).Allows (g.publicInput ω).cfg.host key) :
    NewEdge (books ω) msg.body.items key
      (select (books ω) (g.publicInput ω).epoch msg.body.items) := by
  obtain ⟨leaf,others,chain,parsed,keyEq,path⟩ := ok
  obtain ⟨built,eligible,lastDate,matched⟩ := path_checks path
  obtain ⟨head,_,terminal⟩ := buildPath_eq_some built
  obtain ⟨rest,rfl⟩ := List.head?_eq_some_iff.mp head
  have checks := accepts_of_path path
  have date : validityFailure (Spec.Calendar.DateTime.ofSeconds (g.publicInput ω).epoch)
      leaf = none := by
    cases rest with
    | nil => exact lastDate
    | cons y ys => exact (checks leaf y (.head _)).2.1
  have unknown : ¬ Inventory (books ω) leaf :=
    fun old => denied (allow_issued trust hw date matched keyEq old)
  have roots := (trust ω hw).1
  rw [roots] at terminal built
  obtain ⟨child,parent,chosen,edge,inside,found,absent,which⟩ :=
    first_cut trust hw unknown terminal eligible
  obtain ⟨k,keyOfParent,registered⟩ := recognized_iff.mp found
  have sent : child ∈ leaf :: others := by
    rcases path_source built child inside with root | inList
    · obtain ⟨der,mem,dec⟩ := List.mem_filterMap.mp root
      exact (absent (issuer_inventory trust hw (List.mem_append_left _ mem) dec)).elim
    · exact inList
  obtain ⟨same,coverage⟩ := scan_exact parsed
  let raw := original child (scan msg.body.items)
  have picked : select (books ω) (g.publicInput ω).epoch msg.body.items = raw := by
    simp only [select,same,built,chosen,raw]
  rw [picked]
  obtain ⟨read,atField⟩ := coverage (child,raw) (original_mem (by rw [same]; exact sent))
  have fresh := never_signed read absent
  obtain ⟨alg,_,valid⟩ := checks child parent edge
  have win := forgery_under registered keyOfParent read alg valid (fresh k)
  refine ⟨atField,(forgery_iff _ _).mpr ⟨k,win⟩,?_,?_,child,read,absent,fresh,?_⟩
  · exact fun h => absent (issuer_inventory trust hw h read)
  · intro e he eq
    exact absent ⟨e,he,child,eq ▸ (show Spec.X509.decode raw = some child from read),rfl⟩
  · rcases which with rfl | h
    · exact .inl keyEq
    · exact .inr h

end TlsAuthentication.Foundations.Authority.Cut
