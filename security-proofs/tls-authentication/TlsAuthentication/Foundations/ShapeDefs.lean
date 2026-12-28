module

public import TlsAuthentication.Foundations.CaptureFlight
import all tls.ClientComp

/-! # The record-layer projection of the original handshake trace -/

namespace TlsAuthentication.Targets.Recorder
open Spec.TlsConn

/-- Keep every message and record-layer action, including key changes and CCS.
Only clock and generator requests disappear. -/
@[expose] public def visible (t : Trace) : Trace :=
  t.filter fun step => match step with
    | .action (.draw ..) _ | .action .now _ => false
    | _ => true

@[simp] public theorem visible_append (xs ys : Trace) :
    visible (xs ++ ys) = visible xs ++ visible ys := by
  simp only [visible, List.filter_append]

/-- Both clear directions, up to and including the last ServerHello. -/
@[expose] public def preludeSteps (b : Wire) : Trace :=
  [.action (.send [Wire.bytes b.clientHello]) ()] ++
    b.retry.toList.flatMap (fun p =>
      [.incoming p.1, .action .sendChangeCipherSpec (), .action (.send [Wire.bytes p.2]) ()]) ++
    [.incoming b.serverHello]

/-- Incoming handshake messages opened with the server handshake keys. -/
@[expose] public def protectedSteps (b : Wire) : Trace :=
  [.incoming b.extensions] ++ b.request.toList.map Step.incoming ++
    [.incoming b.certificate, .incoming b.signature, .incoming b.finished]

end TlsAuthentication.Targets.Recorder
