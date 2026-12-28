module

public import TlsAuthentication.Foundations.GeneratorSetup
public import TlsAuthentication.Foundations.Randomness
import all tls.Connection.State
import all tls.Random
import all HostComp

/-!
# First public generator request

The setup part is numbered zero. A first query in any later admissible
part has no prior byte usage. Both experiments preserve the actual
post-draw generator and byte count and consume 32 bytes of the ideal tape.
-/

namespace TlsAuthentication.Foundations.Generator
open Targets Spec.TlsConn

variable {Ω S : Type} {d : Deployment Ω S} {ω : Ω} {rng next : Rng}
  {bs tape : Bytes} {k : Nat} {counts : Spec.HostOp → Nat}

public theorem first_query (positive : 0 < k) (within : k ≤ d.limits.rounds)
    (draw : (rng.draw ⟨d.address, (d.publicInput ω).epoch⟩ .publicDrbg 32).run.runFrom
      (d.host ω k) (fun _ => 0) = (some (bs, next), counts))
    (fits : counts .randomByte ≤ d.limits.bytesPerPart) (long : 32 ≤ tape.length)
    (replace : Bool) :
    query d ω replace {rng, ideal := tape} ⟨0, k, List.replicate 32 0, []⟩ =
      (⟨next, k, counts .randomByte, tape.drop 32, false⟩,
        true :: Circuit.octets (if replace then tape.take 32 else bs)) := by
  simp [query, Nat.ne_of_gt positive, Nat.not_lt.mpr within, Nat.not_lt.mpr fits,
    Nat.not_lt.mpr long, draw]

public theorem first_reply (positive : 0 < k) (within : k ≤ d.limits.rounds)
    (draw : (rng.draw ⟨d.address, (d.publicInput ω).epoch⟩ .publicDrbg 32).run.runFrom
      (d.host ω k) (fun _ => 0) = (some (bs, next), counts))
    (fits : counts .randomByte ≤ d.limits.bytesPerPart) (long : 32 ≤ tape.length)
    (replace : Bool) :
    (query d ω replace {rng, ideal := tape} ⟨0, k, List.replicate 32 0, []⟩).2 =
      true :: Circuit.octets (if replace then tape.take 32 else bs) :=
  congrArg Prod.snd (first_query positive within draw fits long replace)

end TlsAuthentication.Foundations.Generator
