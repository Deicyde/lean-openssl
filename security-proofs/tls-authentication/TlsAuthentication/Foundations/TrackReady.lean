module

public import TlsAuthentication.Foundations.Tracked
public import TlsAuthentication.Foundations.ShapeAction
public import TlsAuthentication.Foundations.AnnotateEffects
import all tls.ClientComp

namespace TlsAuthentication.Targets.Recorder
open Spec.TlsConn Spec.Tlsext

/-- A program about to resume, at the initial call or directly after decoding a message. -/
public structure ReadyFor (p : ClientComp Unit) (cfg : Config) (s : State) (xs : Trace)
    (raw out : Bytes) : Prop where
  config : s.cfg = cfg
  outside : s.received.messagePosition = .outside
  written : Written xs out s.records.writeKeys s.records.sentChangeCipherSpec
  read : Receipt (rx xs) s.records.readKeys s.received.handshakeBytes raw
  path : Follows (handshake cfg) xs p
  cut : xs = [] ∨ ∃ prior m, xs = prior ++ [.incoming m] ∧
    (m.endsRecord = true → s.received.handshakeBytes = [])

end TlsAuthentication.Targets.Recorder
