module

public import TlsAuthentication.Witness.DriverRngDraws
public import TlsAuthentication.Witness.DriverRngTicket
public import TlsAuthentication.Witness.DriverRngCookies
import all TlsAuthentication.Witness.UniformRngSetup
import all Spec
import all tls.Connection
import all tls.Connection.State
import all tls.Random
import all Init.Data.Range.Basic
import all HostComp
import all Partial

/-! # Replaying the four setup requests and the no-draw Ed25519 anchor loading -/

namespace TlsAuthentication.Witness.Site.SampleRun
open Targets Foundations Handshake Spec.TlsConn
open Spec (HostComp HostOp PartialComp Answers)

attribute [local irreducible] law key credential secret Rng.draw Rng.setup
  Spec.TlsConn.setup gridHost profile ca

/-- The complete original setup, including the clock query, the 16-byte
ticket draw, all three 32-byte cookie draws and Ed25519 trust loading.
Only the first draw requests host random bytes. -/
public theorem setup_draws (apart : ∀ s, Spec.Ed25519.publicKey s ≠ Spec.Ed25519.publicKey (derive s))
    (c : Bool) :
    openClient ca (sample c) =
      (.done {cfg := (profile ca (seed c)).cfg, rng := rng0 c}, 48) := by
  have plain : Plain ca := by
    unfold ca Example.issuer
    exact Direct.plain (Example.ca apart)
  exact open_setup (w := sample c) (issue := ca)
    (setup_seq (env := ⟨address,epoch⟩) (plain (seed c)) (setup_request (draw_ticket c))
      (fixed_request (draw_cookie1 c)) (fixed_request (draw_cookie2 c))
      (fixed_request (draw_cookie3 c)))

end TlsAuthentication.Witness.Site.SampleRun
