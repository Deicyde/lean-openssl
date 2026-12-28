module

public import TlsAuthentication.Targets.Client

namespace TlsAuthentication.Targets.Recorder.Progress
open Spec.TlsConn

public abbrev Request := RandomSource × Nat
public abbrev Reply := Request × List UInt8
@[expose] public def event (x : Reply) : Step := .action (.draw x.1.1 x.1.2) x.2

@[expose] public def Small (qs : List Request) : Prop :=
  qs.length < 4294967295 ∧ ∀ q ∈ qs, 0 < q.2 ∧ q.2 < 65536

end TlsAuthentication.Targets.Recorder.Progress
