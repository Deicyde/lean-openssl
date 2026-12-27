module

public import TlsAuthentication.Witness.UniformRngCore
public import TlsAuthentication.Witness.UniformRngSetup
public import TlsAuthentication.Witness.DriverActions
import all TlsAuthentication.Witness.UniformRngSetup
import all tls.Connection
import all tls.Connection.State
import all tls.Random
import all Spec
import all HostComp
import all Partial

/-!
# Uniform setup and three successful ClientHello draws

This result applies to every tape with the example clock and any issuer whose
anchors use the plain loading path. It uses no cryptographic game assumption.
-/
namespace TlsAuthentication.Witness.Site.UniformRng
open Targets Foundations Handshake Spec.TlsConn

attribute [local irreducible] law key credential secret Rng.draw Rng.setup
  Spec.TlsConn.setup gridHost profile

/-- The exact random-generator premises of `Driver.executes` follow from
the anchor formats alone. Even unsupported tapes give these transitions. -/
public theorem draws (issue : Issuer) (plain : Plain issue) (ω : Tape) :
    ∃ (random sid a : Vector UInt8 32) (g₀ g₁ g₂ g₃ : Rng),
      Handshake.openClient issue ω =
        (.done {cfg := (profile issue ω.1.1).cfg, rng := g₀},48) ∧
      (g₀.draw Driver.env .publicDrbg 32).run = .pure (some (random.toList,g₁)) ∧
      (g₁.draw Driver.env .publicDrbg 32).run = .pure (some (sid.toList,g₂)) ∧
      (g₂.draw Driver.env .privateDrbg 32).run = .pure (some (a.toList,g₃)) := by
  obtain ⟨_,_,_,_,random,sid,a,_,_,_,g₀,g₁,g₂,g₃,ticket,c₁,c₂,c₃,hr,hs,ha⟩ :=
    requests (gridHost epoch ω.2 0) Driver.env
  refine ⟨random,sid,a,g₀,g₁,g₂,g₃,?_,hr,hs,ha⟩
  exact SampleRun.open_setup (w := ω) (issue := issue)
    (SampleRun.setup_seq (env := Driver.env) (plain ω.1.1) (SampleRun.setup_request ticket)
      (SampleRun.fixed_request c₁) (SampleRun.fixed_request c₂) (SampleRun.fixed_request c₃))

end TlsAuthentication.Witness.Site.UniformRng
