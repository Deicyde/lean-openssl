module

public import TlsAuthentication.Foundations.DriverSession
public import TlsAuthentication.Foundations.DriverRetry
public import TlsAuthentication.Foundations.DriverClear
public import TlsAuthentication.Foundations.AuthGeneralPrefix
import all TlsAuthentication.Foundations.DriverSession
import all TlsAuthentication.Foundations.AuthGeneralPrefix
import all TlsAuthentication.Foundations.HelloSecret
import all TlsAuthentication.Foundations.CaptureBinding
import all TlsAuthentication.Handshake
import all TlsAuthentication.Targets.Client
import all tls.ClientComp
import all tls.Messages.KeyExchange
import all tls.Messages.Session
import all tls.Wire

/-!
# Reading the accepted Certificate from the client's observed log

Reconstruct the effective ClientHello, run the final ServerHello reader,
and use the resulting handshake secret to scan the input BIO. The
decoder handles both retry and the optional CertificateRequest. The
input byte count supplies the record scan's fuel.
-/

namespace TlsAuthentication.Foundations.Authority.Machine
open Targets Targets.Recorder Recorder.Progress Composition Experiment Spec.TlsConn Spec.Tlsext
open Signatures.Order.Observed

@[expose] public def readCertificate (x : Observation) (offer : Hello) (server : Handshake) :
    Option Bytes :=
  match readServerHello offer ⟨server,true⟩ with
  | .pure initial =>
    let input := Stream.input x
    Stream.certificate (Stream.read initial.serverHandshakeSecret input.length 0 input)
  | _ => none

@[expose] public def clientCertificate (addr : Vector UInt8 4) (host : Spec.Host)
    (st : Spec.TlsConn.State) (cfg : Config) (x : Observation) : Option Bytes := do
  let (retry,server) ← serverMessages x
  let offer ← effective addr host st x.log cfg retry
  readCertificate x offer server

public theorem client_certificate {addr : Vector UInt8 4} {host : Spec.Host}
    {st last : Spec.TlsConn.State} {r : Recorder} {sample : Sample}
    {x : Observation} {t : Trace} {b : Wire} {w : Flight}
    (cap : Captured r addr sample x last t b w) (bio : b.FromBIO x last w)
    (logged : Logged r addr host 0 st x.log last t)
    (limit : firstHelloSize sample.config ≤ Spec.Tlsrecord.maxPlaintextLength) :
    clientCertificate addr host st sample.config x = some w.certificate.body.items := by
  have wire := cap.2.2.2.2.1
  have valid := Recorder.valid_wire wire cap.2.2.2.2.2.1
  have same := (Recorder.same_messages wire cap.2.2.2.2.2.2.1).1
  obtain ⟨_,_,_,_,_,_,_,_,_,_,⟨_,neg⟩,_⟩ := cap.2.2.2.2.2.2.1
  obtain ⟨offer,initial,built,read,_,next⟩ := neg
  have secret := (unchanged (b := b) (initial := initial) (before := w.before) next).1
  have full : (⟨b.serverHello.toHandshake,true⟩ : Incoming) = b.serverHello := by
    rw [← Recorder.hello_boundary read]
  simp only [clientCertificate,server_messages cap bio,effective_offer logged limit built,
    Option.bind_eq_bind,Option.bind_some,readCertificate,full,silent_value read rfl,secret,same]
  exact Stream.cert_prefix valid (protected_input bio)

public theorem client_certificate_no_history (addr : Vector UInt8 4) (host : Spec.Host)
    (st : Spec.TlsConn.State) (cfg : Config) (x : Observation) :
    clientCertificate addr host st cfg ⟨x.log,none,x.events⟩ =
      clientCertificate addr host st cfg x := rfl

end TlsAuthentication.Foundations.Authority.Machine
