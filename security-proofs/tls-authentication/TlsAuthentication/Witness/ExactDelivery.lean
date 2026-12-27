module

public import TlsAuthentication.Witness.UniformDelivery
import all TlsAuthentication.Witness.Progress
import all TlsAuthentication.Witness.Interoperation
import all TlsAuthentication.Witness.ClientCalls
import all TlsAuthentication.Witness.Flight
import all TlsAuthentication.Witness.Site
import all Spec
import all tls.Connection
import all tls.Messages.HelloChecks
import all Partial

/-!
# Exact success probability and the exceptional server random

If the service draws the HelloRetryRequest sentinel it remains silent.
We prove that the original relay then stops after draining the request.
This gives equality, with no conditioning on successful or terminating runs.
-/
namespace TlsAuthentication

namespace Composition.Law
open scoped Classical

public theorem probability_not {Ω : Type} (d : Law Ω) (P : Ω → Prop) :
    d.probability (fun ω => ¬ P ω) = 1 - d.probability P := by
  have mass : d.mass (fun ω => ¬ P ω) + d.mass P = d.total := by
    unfold Law.mass total
    generalize d.weights = ws
    induction ws with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.map_cons, List.sum_cons]
      rw [← ih]
      by_cases hx : P x.1 <;> simp only [hx, not_true_eq_false, not_false_eq_true,
        ↓reduceIte] <;> omega
  apply (Rat.add_right_cancel (c := d.probability P))
  rw [Rat.sub_add_cancel, probability, probability, Rat.div_def, Rat.div_def, ← Rat.add_mul, ← Rat.natCast_add, mass]
  exact Rat.mul_inv_cancel _ (Rat.lt_iff_le_and_ne.mp d.total_pos).2.symm

end Composition.Law

namespace Witness.Site.Example
open Targets Foundations Composition Experiment Spec.TlsConn Spec.TlsClient
attribute [local irreducible] law key credential secret Spec.TlsConn.setup Spec.TlsConn.step
  Channel.serverExchange
variable {derive : Issuance.Derive}
  (apart : ∀ s, Spec.Ed25519.publicKey s ≠ Spec.Ed25519.publicKey (derive s))
local notation "I" => issuer derive
local notation "R" => Direct.responder front
local notation "D" => deployment I R

private theorem silent (issue : Issuer) (ω : Tape) (hw : law.support ω)
    (reserved : Reserved ω) (xs : Bytes) :
    ((server issue R).receive (initial ω.1) 0 xs).2.1 = [] := by
  have sent : ∀ slot draft, (Direct.respond front (secret (initial ω.1).seed)
      (initial ω.1).coins.val slot draft).1 = [] := by
    intro slot draft
    unfold Direct.respond
    rw [initial_coins ω hw]
    unfold Reserved at reserved
    split <;> first | rfl | skip
    split <;> first | rfl | skip
    split <;> first | rfl | skip
    rw [ite_eq_left reserved]
  change (receive issue R (initial ω.1) 0 xs).2.1 = []
  rw [receive, ite_eq_left ⟨rfl,rfl⟩]
  dsimp only
  split
  · rfl
  · exact sent _ _

include apart

private theorem reserved_stops (ω : Tape) (hw : law.support ω) (reserved : Reserved ω) :
    ¬ Raw D (Handshake.program derive front) ω := by
  rintro ⟨view, done, yes, _⟩
  let p := profile I ω.1.1
  let srv := server I R
  let w := Handshake.widths
  have pub : (Circuit.initialBits p).length = w.publicBits :=
    profile_width I (Direct.inventory (ca apart)) (widths derive) 616 _ ((support ω).mp hw).1.1
  obtain ⟨b, fixed⟩ := execute_iff.mp done
  obtain ⟨s, last, start, plays, _⟩ := run_iff.mp fixed
  obtain ⟨mid, step, size⟩ := (client_steps apart).first ω hw s start
  obtain ⟨tail, log⟩ := first_two srv (initial ω.1) p w Handshake.address
    (gridHost epoch ω.2) s mid view.log view.world step size b plays
  rw [log] at b yes
  have rest := after_drain srv (initial ω.1) p w _ tail _ b
  obtain ⟨send, pos⟩ := Relay.send_bytes w p mid.transport.output pub size
    (show 2 ≤ 191 by decide) (show 191 ≤ 65535 by decide)
  rw [send, compile] at rest
  have silent' : (srv.receive (initial ω.1) 0 mid.transport.output).2.1 = [] :=
    silent I ω hw reserved _
  dsimp only at rest
  rw [silent', Relay.feed_empty w p _ pos, compile, Schedule.plan] at rest
  have empty := stopped rest
  subst tail
  simp [show Result.ret 1 ≠ Result.ret (-1) by decide] at yes

/-- Pointwise characterization for the original five-round circuit. -/
public theorem delivery_iff (ω : Tape) (hw : law.support ω) :
    Raw D (Handshake.program derive front) ω ↔ ¬ Reserved ω :=
  ⟨fun ok reserved => reserved_stops apart ω hw reserved ok, ordinary_delivery apart ω hw⟩

public theorem delivery_probability :
    law.probability (Raw D (Handshake.program derive front)) = 1 - 1 / 2^256 := by
  rw [law.probability_congr (P := Raw D (Handshake.program derive front))
    (Q := fun ω => ¬ Reserved ω) (delivery_iff apart), law.probability_not, reserved_probability]

end Witness.Site.Example
end TlsAuthentication
