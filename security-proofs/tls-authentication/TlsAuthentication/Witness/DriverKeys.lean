module
public import TlsAuthentication.Witness.SampleRun
import all TlsAuthentication.Witness.SampleRun
import all TlsAuthentication.Witness.Site
import all Block
import all Curve25519
import all Ed25519
import all Ed25519Theorems
import all Endian
import all Notation
import all Sha2
import all X25519

/-! # Kernel-checked Ed25519 inequalities for the two enrollment cases -/

namespace TlsAuthentication.Witness.Site.SampleRun

set_option maxRecDepth 100000
set_option maxHeartbeats 3000000

public theorem backupKeysDiffer : Spec.Ed25519.publicKey first ≠ Spec.Ed25519.publicKey other := by decide +kernel

public theorem ordinaryKeysDiffer : Spec.Ed25519.publicKey (half (seed false) 0) ≠
    Spec.Ed25519.publicKey (half (seed false) 32) := by decide +kernel

public theorem derive_apart (s : Issuance.Seed) :
    Spec.Ed25519.publicKey s ≠ Spec.Ed25519.publicKey (derive s) :=
  separated backupKeysDiffer s

end TlsAuthentication.Witness.Site.SampleRun
