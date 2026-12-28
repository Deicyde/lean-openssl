module

public import TlsAuthentication.Foundations.GeneratorCapture
public import TlsAuthentication.Foundations.GeneratorProbe
public import TlsAuthentication.Witness.UniformRng
public import TlsAuthentication.Witness.Example
import all TlsAuthentication.Witness.Widths
import all Spec
import all tls.Connection
import all tls.Connection.State
import all tls.Random
import all HostComp
import all Partial

/-!
# One generator route and one input width for the one-slot site

The first public draw after setup makes no host requests for this site.
The generator can therefore ask for that draw on part one even when the
first actual connect used a later part. This changes no client schedule.
The encoding width counts both authority data and the full service tape.
-/

namespace TlsAuthentication.Witness.Site
open Targets Foundations Spec.TlsConn

attribute [local irreducible] law key credential secret Rng.draw Rng.setup
  Spec.TlsConn.setup gridHost Generator.FirstRequest

variable {issue : Issuer} {r : Responder} {ω : Tape} {bs : Bytes} {k : Nat}

private theorem initial_rng {rng : Rng}
    (start : Handshake.openClient issue ω =
      (.done {cfg := (profile issue ω.1.1).cfg, rng}, 48)) :
    (Rng.setup Driver.env (profile issue ω.1.1).cfg).run.run (gridHost epoch ω.2 0) =
      .done rng := by
  have done : (Spec.TlsConn.setup Handshake.address (profile issue ω.1.1).cfg).run.run
      (gridHost epoch ω.2 0) = .done {cfg := (profile issue ω.1.1).cfg, rng} :=
    congrArg Prod.fst start
  have h := Generator.setup_rng done
  rw [grid_clock] at h
  exact h

/-- Every viable first query has the same reply when routed to part one.
No support restriction or assumption on the public input width is needed. -/
public theorem first_request_one (plain : Plain issue)
    (req : Generator.FirstRequest (deployment issue r) ω bs k) :
    Generator.FirstRequest (deployment issue r) ω bs 1 := by
  unfold Generator.FirstRequest at req ⊢
  obtain ⟨len, _, _, rng, next, counts, setup, draw, fits⟩ := req
  obtain ⟨_, _, _, g, _, _, _, start, first, _⟩ := UniformRng.draws issue plain ω
  have fixed := initial_rng start
  change (Rng.setup Driver.env (profile issue ω.1.1).cfg).run.run (gridHost epoch ω.2 0) =
    .done rng at setup
  have eq := Spec.Partial.done.inj (setup.symm.trans fixed)
  refine ⟨len, Nat.zero_lt_one, (by decide : 1 ≤ 64), rng, next, counts, setup, ?_, fits⟩
  change (rng.draw Driver.env .publicDrbg 32).run.runFrom (gridHost epoch ω.2 k)
    (fun _ => 0) = _ at draw
  change (rng.draw Driver.env .publicDrbg 32).run.runFrom (gridHost epoch ω.2 1)
    (fun _ => 0) = _
  rw [eq, first, Spec.HostComp.runFrom] at draw ⊢
  exact draw

public theorem aux_width (issue : Issuer) (r : Responder) {n m : Nat}
    (valid : InventoryFor issue) (sizes : CertificateWidths issue n m)
    {ω : Tape} (hw : law.support ω) :
    (Generator.Probe.aux (deployment issue r) (plan issue r) (enrollment issue) ω).length =
      675 + 5*octetWidth n + 2*octetWidth m + octetWidth 96 := by
  rw [Generator.Probe.aux, List.length_append, octet_length, service_length,
    authority_width issue r valid sizes ω ((support ω).mp hw).1.1]

namespace Example

variable {derive : Issuance.Derive}

public theorem first_request_one
    (apart : ∀ s, Spec.Ed25519.publicKey s ≠ Spec.Ed25519.publicKey (derive s))
    (req : Generator.FirstRequest (deployment (issuer derive) r) ω bs k) :
    Generator.FirstRequest (deployment (issuer derive) r) ω bs 1 :=
  Site.first_request_one (Direct.plain (ca apart)) req

public theorem aux_width
    (apart : ∀ s, Spec.Ed25519.publicKey s ≠ Spec.Ed25519.publicKey (derive s))
    (hw : law.support ω) :
    (Generator.Probe.aux (deployment (issuer derive) r) (plan (issuer derive) r)
      (enrollment (issuer derive)) ω).length = 15885 := by
  rw [Site.aux_width (issuer derive) r (Direct.inventory (ca apart)) (widths derive) hw]
  decide +kernel

end Example
end TlsAuthentication.Witness.Site
