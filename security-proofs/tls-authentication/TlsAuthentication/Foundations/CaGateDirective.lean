module

public import TlsAuthentication.Foundations.CaGateRouting
public import TlsAuthentication.Foundations.SignServiceIndex
import all TlsAuthentication.Foundations.Service
import all TlsAuthentication.Foundations.Resources
import all TlsAuthentication.Foundations.SignServiceQuery
import all TlsAuthentication.Targets.Game
import all tls.Wire

/-! # Recovering the service instruction from its public bit string

The routing code omits the key of a certificate draft. Read the first public
grant matching the leaf and use the public directory invariant to recover
exactly the requested verification key, even when multiple grants match.
-/

namespace TlsAuthentication.Foundations.Authority.Machine
open Targets Experiment Circuit Spec.TlsConn Spec.Tlsext
open Signatures.Order Signatures.Order.ServiceRun

@[expose] public def readDirective (p : PublicInput) : Bits → Option Service.Directive
  | [false,false] => some .buffer
  | [false,true] => some .reject
  | true :: false :: bs => do
    let (raw,bs) ← readOctets bs
    let first ← readHandshake raw
    let retry ← readIncoming bs
    pure (.retry first retry)
  | true :: true :: bs => do
    let (raw,bs) ← readOctets bs
    let offer ← readHandshake raw
    let (group,bs) ← readWord bs
    let (name,bs) ← readOctets bs
    let (alg,bs) ← readWord bs
    let (ext,bs) ← readIncomingTail bs
    let (req,bs) ← readVector readIncomingTail bs
    let cert ← readIncoming bs
    let key ← Source.keyAt p (leafIndex p (indices p) cert)
    pure (.issue ⟨offer,group,name,key,alg,ext,req.head?,cert⟩)
  | _ => none

public theorem read_directive {p : PublicInput} {choice : Service.Directive}
    (published : ∀ g ∈ p.directory, ∃ der cert, p.publicCertificates[g.certificateIndex]? = some der ∧
      Spec.X509.decode der = some cert ∧
      Spec.Keys.publicKey cert.tbsCertificate.subjectPublicKeyInfo = some g.key)
    (registered : ∀ draft, choice = .issue draft → Service.Enrolled p draft) :
    readDirective p (Cost.directive choice) = some choice := by
  cases choice with
  | buffer | reject => rfl
  | retry first retry =>
    simp only [Cost.directive,List.cons_append,List.nil_append,
      readDirective,read_octets,read_handshake,read_incoming,Bind.bind,Option.bind,Pure.pure]
  | issue draft =>
    have enrolled := registered draft rfl
    have found := locate_grant published enrolled
    obtain ⟨grant,mem,same,_⟩ := enrolled
    rw [Source.keyAt_eq.mpr (handle_ok ⟨grant,mem,same⟩)] at found
    have vector := read_vector (one := readIncomingTail) (encode := Cost.incoming)
      draft.request.toList (Cost.incoming draft.certificate)
      (fun m => by simp [Cost.incoming]) (fun v _ => read_incoming_tail v)
    have req : draft.request.toList.head? = draft.request := by cases draft.request <;> rfl
    simp only [Cost.directive,List.append_assoc,List.cons_append,List.nil_append,readDirective,
      read_octets,read_handshake,read_word,read_incoming_tail,vector,read_incoming,found,req,
      Bind.bind,Option.bind,Pure.pure]

end TlsAuthentication.Foundations.Authority.Machine
