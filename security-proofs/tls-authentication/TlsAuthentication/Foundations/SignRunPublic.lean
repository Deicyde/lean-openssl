module

public import TlsAuthentication.Foundations.SignRunVector
import all TlsAuthentication.Foundations.SignOnline
import all TlsAuthentication.Foundations.SignSynthesisRound
import all TlsAuthentication.Foundations.SignGeneralPolicy
import all TlsAuthentication.Targets.Adversary
import all TlsAuthentication.Targets.Game
import all tls.Config
import all tls.Wire

/-!
# Recover public input from the raw signing tape

The directory encoding carries certificate indices, omitting the public
keys. Recover each key from the published certificate using the original
X.509 parser. Check the dependent configuration fields as part of
construction. The round-trip result also identifies the exact suffix.
-/

namespace TlsAuthentication.Foundations.Signatures.Order.ServiceRun
open Targets Circuit Spec.TlsConn

@[expose] public def makeConfig (host : Bytes) (groups shares schemes : List UInt16)
    (anchors : List Bytes) : Option Config :=
  if ok : (groups ≠ [] ∧ groups ⊆ supportedGroups) ∧
      (shares ≠ [] ∧ shares.Sublist groups) ∧
      (schemes ≠ [] ∧ schemes ⊆ supportedSignatureAlgorithms) ∧
      (∀ a ∈ anchors, (Spec.X509.decode a).isSome) ∧
      (1 ≤ host.length ∧ host.length ≤ 255)
  then some ⟨groups,shares,schemes,anchors,host,ok.1,ok.2.1,ok.2.2.1,ok.2.2.2.1,ok.2.2.2.2⟩
  else none

public theorem make_config (cfg : Config) :
    makeConfig cfg.host cfg.groups cfg.keyShareGroups cfg.signatureAlgorithms cfg.anchors =
      some cfg := by
  rw [makeConfig,dite_eq_left ⟨cfg.groups_supported,cfg.keyShareGroups_sublist,
    cfg.signatureAlgorithms_supported,cfg.anchors_parse,cfg.host_length⟩]

@[expose] public def readGrant (certificates : List Bytes) (bs : Bits) :
    Option (Grant × Bits) := do
  let (name,data) ← readOctets bs
  let (idx,data) := readNumber data
  let (start,data) := readNumber data
  let (stop,tail) := readNumber data
  let der ← certificates[idx]?
  let cert ← Spec.X509.decode der
  let key ← Spec.Keys.publicKey cert.tbsCertificate.subjectPublicKeyInfo
  return (⟨name,key,idx,start,stop⟩,tail)

variable {p : PublicInput}

public theorem read_directory (pub : ∀ h ∈ p.directory, ∃ der cert,
    p.publicCertificates[h.certificateIndex]? = some der ∧ Spec.X509.decode der = some cert ∧
    Spec.Keys.publicKey cert.tbsCertificate.subjectPublicKeyInfo = some h.key) (more : Bits) :
    readVector (readGrant p.publicCertificates)
      (vectorBits (fun d => octets d.name ++ natBits d.certificateIndex ++
        natBits d.start ++ natBits d.stop) p.directory ++ more) = some (p.directory,more) := by
  apply read_vector
  · intro h
    simp only [List.length_append,natBits,List.length_cons,List.length_nil]
    omega
  intro h member tail
  obtain ⟨der,cert,lookup,decoded,key⟩ := pub h member
  simp only [readGrant,List.append_assoc,read_octets,number_read,Bind.bind,Option.bind,
    lookup,decoded,key,Pure.pure]

@[expose] public def readPublicWithTail (bs : Bits) : Option (PublicInput × Bits) := do
  let (host,data) ← readOctets bs
  let (groups,data) ← readVector readWord data
  let (shares,data) ← readVector readWord data
  let (schemes,data) ← readVector readWord data
  let (anchors,data) ← readVector readOctets data
  let cfg ← makeConfig host groups shares schemes anchors
  let (epoch,data) := readNumber data
  let (certificates,data) ← readVector readOctets data
  let (directory,tail) ← readVector (readGrant certificates) data
  return (⟨cfg,epoch,directory,certificates⟩,tail)

@[expose] public def readPublic (bs : Bits) : Option PublicInput :=
  (readPublicWithTail bs).map Prod.fst

public theorem read_public_tail (pub : ∀ h ∈ p.directory, ∃ der cert,
    p.publicCertificates[h.certificateIndex]? = some der ∧ Spec.X509.decode der = some cert ∧
    Spec.Keys.publicKey cert.tbsCertificate.subjectPublicKeyInfo = some h.key) (more : Bits) :
    readPublicWithTail (initialBits p ++ more) = some (p,more) := by
  have directory := read_directory pub more
  simp only [List.append_assoc] at directory
  simp only [readPublicWithTail,initialBits,List.append_assoc,read_octets,read_words,read_arrays,
    make_config,number_read,directory,Bind.bind,Option.bind,Pure.pure]

public theorem read_public (pub : ∀ h ∈ p.directory, ∃ der cert,
    p.publicCertificates[h.certificateIndex]? = some der ∧ Spec.X509.decode der = some cert ∧
    Spec.Keys.publicKey cert.tbsCertificate.subjectPublicKeyInfo = some h.key) (more : Bits) :
    readPublic (initialBits p ++ more) = some p := by
  rw [readPublic,read_public_tail pub]
  rfl

open Composition Experiment Online
variable {Ω S : Type} {d : Deployment Ω S} {a : d.Attacker} {x : Observation}
  {plan : ServicePlan S} {q : Resources} {en : Enrollment Ω} {z : Advice d}

public theorem read_live_tail (env : Conditional.Environment d plan en q)
    (u : Supported d plan q a z)
    (done : execute (spec d.address) (d.game.sample a u.val).input = .done x) (i : Nat) :
    readPublicWithTail (live i u) =
      some (d.publicInput u.val,replies (calls d plan a u.val x) i) := by
  rw [live,Synthesis.tape_eq i u.property.2 done,feed]
  exact read_public_tail (env.registry.handles u.val u.property.1).1 _

public theorem read_live (env : Conditional.Environment d plan en q)
    (i : Nat) (u : Supported d plan q a z) :
    readPublic (live i u) = some (d.publicInput u.val) := by
  obtain ⟨_,done,_⟩ := u.property.2.2.2
  rw [readPublic,read_live_tail env u done i]
  rfl

end TlsAuthentication.Foundations.Signatures.Order.ServiceRun
