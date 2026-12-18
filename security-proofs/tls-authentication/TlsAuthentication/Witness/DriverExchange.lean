module
public import TlsAuthentication.Witness.DriverRngData
import all TlsAuthentication.Witness.SampleRun
import all TlsAuthentication.Witness.DriverRngData
import all Curve25519
import all Endian
import all X25519
import all Block
import all ZMod

/-! # Nonzero exchange on the two sampled client scalars -/
namespace TlsAuthentication.Witness.Site.SampleRun

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

@[expose] public def serverScalar (c : Bool) : Vector UInt8 32 :=
  ⟨((coins c).drop 32).toArray, by simp [coins,stream]⟩

public theorem server_bytes (c : Bool) :
    ((sample c).1.2.drop 32).take 32 = (serverScalar c).toList := by
  change ((coins c ++ List.replicate 32 0).drop 32).take 32 = _
  rw [List.drop_append_of_le_length (by simp [coins,stream])]
  have len : ((coins c).drop 32).length = 32 := by simp [coins,stream]
  rw [List.take_append_of_le_length (by omega),List.take_of_length_le (by omega)]
  simp [serverScalar]

public theorem exchange_nonzero (c : Bool) :
    Spec.X25519.isAllZero (Spec.X25519.sharedSecret (serverScalar c)
      (Spec.X25519.publicKey (priv32 c))) = false := by
  cases c <;> decide +kernel

end TlsAuthentication.Witness.Site.SampleRun
