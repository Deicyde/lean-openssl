module

public import TlsAuthentication.Witness.FirstConnect
public import TlsAuthentication.Witness.DriverKeys
import all TlsAuthentication.Witness.SampleRun
import all Spec

/-!
# Unconditional reference delivery for the explicit example

The backup derivation uses two public test keys. Its separation property
is proved by the kernel. No secrecy claim about these fixtures is made.
-/
namespace TlsAuthentication.Witness.Site.SampleRun
open Targets Foundations Composition Spec.TlsConn

attribute [local irreducible] law key secret credential

public theorem all_client_steps : Direct.ClientSteps ca Example.front :=
  Example.client_steps derive_apart

public theorem all_ordinary (ω : Tape) (hw : law.support ω) (fresh : ¬ Reserved ω) :
    Handshake.Accepted ca Example.front ω :=
  Example.ordinary_acceptance derive_apart ω hw fresh

public theorem live :
    Interoperates (deployment ca peer) (Handshake.program derive Example.front) minDelivery :=
  Example.interoperation derive_apart

public theorem exact_delivery :
    law.probability (Raw (deployment ca peer) (Handshake.program derive Example.front)) =
      1 - 1 / 2^256 :=
  Example.delivery_probability derive_apart

public theorem exact_implementation_delivery (v : VerifiedImplementation (deployment ca peer).address)
    (domain : Example.RelayDomain (derive := derive) v) :
    let d := deployment ca peer
    let a := Handshake.program derive Example.front
    law.probability (Observed v.impl (fun ω => (d.game.sample a ω).input) fun ω view =>
      (Call.connect, Result.ret 1) ∈ view.log ∧ Delivered (d.game.log a ω view) view) =
      1 - 1 / 2^256 :=
  Example.implementation_delivery derive_apart v domain

open Conditional Calibration
local notation "D" => deployment ca peer
local notation "P" => plan ca peer
local notation "A" => Handshake.program derive Example.front

variable {v : VerifiedImplementation (deployment ca peer).address}

/-- Both issuer branches have supported, fresh, successful calls with the
same observation on both clients. Only the relay's proof domain is used. -/
public theorem shared_branches (domain : Example.RelayDomain (derive := derive) v) (c : Bool) :
    law.support (sample c) ∧ ∃ view,
      execute (spec (D).address) ((D).game.sample A (sample c)).input = .done view ∧
      execute v.impl ((D).game.sample A (sample c)).input = .done view ∧
      (Call.connect, Result.ret 1) ∈ view.log ∧ Delivered ((D).game.log A (sample c) view) view ∧
      Fresh ((D).publicInput (sample c)) ((D).game.log A (sample c) view) := by
  have hw : law.support (sample c) := supported c (spare := List.replicate 32 0)
    (tail := List.replicate 16592 0) List.length_replicate List.length_replicate
  obtain ⟨view, done, yes, delivered⟩ := Example.ordinary_delivery derive_apart
    (sample c) hw (ordinary c (List.replicate 32 0) (List.replicate 16592 0))
  have covered := Example.relay_covered derive_apart v domain _ hw
  exact ⟨hw, view, done, (Composition.compose v _ covered).trans done, yes, delivered,
    delivered_fresh _ delivered⟩

/-- No successful run, size or backup key inequality remains to be supplied. -/
public theorem instance_iff (inputs : Example.DeploymentInputs derive v) :
    Instance D P (enrollment ca) v resources errors A ↔ Direct.Eight ca Example.front :=
  Example.fixed_instance derive_apart inputs

public theorem realizable (inputs : Example.DeploymentInputs derive v)
    (games : Direct.Eight ca Example.front) : Realizable D P (enrollment ca) v :=
  Example.fixed_realizable derive_apart inputs games

/-- Conditional on the remaining site and reduction work, with exactly
the original completion goal. No deployment existence claim is admitted. -/
public theorem complete_of_work {ann : Recorder.Annotation}
    (inputs : Example.DeploymentInputs derive v) (games : Direct.Eight ca Example.front)
    (inv : Example.DriverInvariant derive ann)
    (proofs : ∀ q e, Environment D P (enrollment ca) q →
      Primitives D P (enrollment ca) q e → Example.ProofWork derive ann q e) :
    Complete D P (enrollment ca) v :=
  Example.complete_of_work derive_apart inputs games inv proofs

end TlsAuthentication.Witness.Site.SampleRun
