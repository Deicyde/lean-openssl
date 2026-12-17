module

public import TlsAuthentication.Witness.SampleRun
import all TlsAuthentication.Witness.FlightSize
import all TlsAuthentication.Witness.Flight
import all Spec
import all tls.Connection
import all tls.Connection.State
import all HostComp
import all Partial
import all tls.Messages.HelloChecks

/-!
# Relating a successful execution to the original ClientSteps obligations

The pointwise statements are the original calls. Extending from a single
tape to all ordinary tapes requires a further proof. The first call never
observes the server coins, so a separate retry-sentinel run is unnecessary.
-/

namespace TlsAuthentication.Witness.Site.Handshake
open Targets Foundations Composition Spec.TlsConn Spec.TlsClient
attribute [local irreducible] law key credential secret Spec.TlsConn.setup Spec.TlsConn.step

variable {issue : Issuer} {f : Direct.Front} {ω : Tape}

/-- A nonempty reply from this responder entails that a public request
was selected and the server exchange succeeded on that request. -/
public theorem active_of_accepted (hw : law.support ω) (ok : Accepted issue f ω)
    (mid : Client) (started : Started issue ω mid) : Direct.Active issue f ω mid := by
  have len := (second ok mid started).1
  rw [Direct.response_eq] at len
  cases sel : f.select (profile issue ω.1.1) (Direct.pending mid) with
  | none => rw [sel] at len; contradiction
  | some d =>
    refine ⟨d, sel, ?_⟩
    intro offer client parsed failed
    obtain ⟨_, read, _, _, _, _, found, _⟩ := parsed
    simp only [sel, Direct.responder, Direct.respond, read, found, initial_coins ω hw,
      failed, List.length_nil] at len
    contradiction

/-- This version quantifies over every possible setup result, as in the
original deployment statement. -/
public theorem first_of_accepted (ok : Accepted issue f ω) (st : Client)
    (init : (setup address (profile issue ω.1.1).cfg).run.run
      (gridHost epoch ω.2 0) = .done st) :
    ∃ mid : Client, stepAt (spec address) (gridHost epoch ω.2) 0 st .connect =
      .done (mid, .ret (-1)) ∧ mid.transport.output.length = 191 := by
  obtain ⟨mid,_,_,_,_,⟨s,beginning,first,len⟩,_⟩ := connects ok
  have eq : s = st := Spec.Partial.done.inj (beginning.symm.trans init)
  subst st
  exact ⟨mid,first,len⟩

/-- If the *remaining* ordinary prefixes are ever covered, these checks
suffice for the exact original universal ClientSteps. This theorem does
not assume or infer coverage from the two sample executions. -/
public theorem steps_of_all
    (every : ∀ x, law.support x → ¬ Reserved x → Accepted issue f x) :
    Direct.ClientSteps issue f where
  first := by
    intro x hw st init
    let y : Tape := ((x.1.1, List.replicate 96 0), x.2)
    have hy : law.support y := (support _).mpr
      ⟨⟨((support x).mp hw).1.1, List.length_replicate⟩, ((support x).mp hw).2⟩
    have ordinary : ¬ Reserved y := by
      change (List.replicate 96 (0 : UInt8)).take 32 ≠ helloRetryRequestRandom.toList
      decide +kernel
    exact first_of_accepted (every y hy ordinary) st init
  selectedRequest := fun x hw fresh => active_of_accepted hw (every x hw fresh)
  second := by
    intro x hw fresh mid started _ _
    obtain ⟨_,last,finish,_⟩ := second (every x hw fresh) mid started
    exact ⟨last,finish⟩

end TlsAuthentication.Witness.Site.Handshake
