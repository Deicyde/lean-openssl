module

public import TlsAuthentication.Foundations.ReplayServerEmit
import all tls.Wire
import all tls.Wire.Presentation
import all tls.Messages.Session

/-! # Service state needed for an adaptive interaction

No identity of hidden service states is required. Inactive and out-of-range
slots must be silent. For an active slot the public plan determines the next
directive, and the constrained issuance transition determines its result.
-/

namespace TlsAuthentication.Foundations.ReplayServer
open Targets Experiment Spec.TlsConn Spec.TlsClient Spec.Tlsext Service

/-- The fields that can affect responses, subsequent slots and disclosures. -/
public structure Agree {S : Type} (srv : Server S) (plan : ServicePlan S) (s u : S) : Prop where
  profile : plan.profile s = plan.profile u
  credential : srv.credential s = srv.credential u
  ephemeral : ∀ i, i < plan.slots → srv.ephemeral s i = srv.ephemeral u i
  signing : ∀ i, i < plan.slots → plan.signCoins s i = plan.signCoins u i
  slots : ∀ i, i < plan.slots → plan.slot s i = plan.slot u i

variable {Ω S A : Type} {srv : Server S} {plan : ServicePlan S} {s u s' u' : S}
  {slot : Slot} {d : Draft} {id : Nat} {packet reply reply' : Bytes} {log log' : History}

private theorem selected_unique {offer offer' : ClientHello} {client client' : KeyShareEntry}
    (x : Selected slot d offer client) (y : Selected slot d offer' client') :
    offer = offer' ∧ client = client' := by
  have first := Option.some.inj (x.2.1.symm.trans y.2.1)
  subst offer'
  exact ⟨rfl, Option.some.inj (x.2.2.2.2.2.2.1.symm.trans y.2.2.2.2.2.2.1)⟩

private theorem negotiated_unique {offer : ClientHello} {group : NamedGroup}
    {random share : Bytes} {hello : Incoming} {suite suite' : Spec.Tls13.Suite}
    (x : Negotiated slot offer group random share hello suite)
    (y : Negotiated slot offer group random share hello suite') : suite = suite' := by
  obtain ⟨_, _, a, _, read, _, _, _, _, _, _, _, _, pick, _⟩ := x
  obtain ⟨_, _, b, _, read', _, _, _, _, _, _, _, _, pick', _⟩ := y
  have eq := Option.some.inj (read.symm.trans read')
  subst b
  exact Option.some.inj (pick.symm.trans pick')

private theorem silent (x : reply = [] ∧ log = []) (y : reply' = [] ∧ log' = []) :
    reply = reply' ∧ log = log' := ⟨x.1.trans y.1.symm, x.2.trans y.2.symm⟩

public theorem Agree.send (rel : Agree srv plan s u) (hi : id < plan.slots)
    (x : plan.Send srv s id slot d reply log) (y : plan.Send srv u id slot d reply' log') :
    reply = reply' ∧ log = log' := by
  unfold ServicePlan.Send at x y
  dsimp only at x y
  rw [rel.ephemeral id hi, rel.profile, rel.signing id hi, rel.credential] at x
  obtain ⟨_, _, offer, client, sel, x⟩ := x
  obtain ⟨_, _, other, entry, sel', y⟩ := y
  obtain ⟨rfl, rfl⟩ := selected_unique sel sel'
  split at x
  · rename_i no
    rw [no] at y
    exact silent x y
  rename_i someShare
  rw [someShare] at y
  dsimp only at y
  split at x
  · rename_i retry
    rw [ite_eq_left retry] at y
    exact silent x y
  rename_i regular
  rw [ite_eq_right regular] at y
  obtain ⟨suite, neg, x⟩ := x
  obtain ⟨other, neg', y⟩ := y
  obtain rfl := negotiated_unique neg neg'
  split at x
  · rename_i no
    rw [no] at y
    exact silent x y
  rename_i yes
  rw [yes] at y
  exact emit_unique x y

/-- One receive preserves the fields needed by every continuation. -/
public theorem Agree.step (rel : Agree srv plan s u)
    (x : plan.Step srv s id packet s' reply log)
    (y : plan.Step srv u id packet u' reply' log') :
    reply = reply' ∧ log = log' ∧ Agree srv plan s' u' := by
  unfold ServicePlan.Step at x y
  have active : (id < plan.slots ∧ (plan.slot s id).consumed = false) ↔
      (id < plan.slots ∧ (plan.slot u id).consumed = false) :=
    ⟨fun h => ⟨h.1, by rw [← rel.slots id h.1, h.2]⟩,
     fun h => ⟨h.1, by rw [rel.slots id h.1, h.2]⟩⟩
  split at x
  · rename_i running
    rw [ite_eq_left (active.mp running)] at y
    obtain ⟨prof, cred, eph, coins, slots, x⟩ := x
    obtain ⟨prof', cred', eph', coins', slots', y⟩ := y
    rw [rel.profile, rel.slots id running.1] at x
    have result : reply = reply' ∧ log = log' ∧ plan.slot s' id = plan.slot u' id := by
      split at x
      · rename_i eq
        rw [eq] at y
        exact ⟨x.1.trans y.1.symm, x.2.1.trans y.2.1.symm, x.2.2.trans y.2.2.symm⟩
      · rename_i eq
        rw [eq] at y
        exact ⟨x.1.trans y.1.symm, x.2.1.trans y.2.1.symm, x.2.2.trans y.2.2.symm⟩
      · rename_i eq
        rw [eq] at y
        exact ⟨x.2.1.trans y.2.1.symm, x.2.2.1.trans y.2.2.1.symm, x.2.2.2.trans y.2.2.2.symm⟩
      · rename_i eq
        rw [eq] at y
        obtain ⟨same, entries⟩ := rel.send running.1 x.2 y.2
        exact ⟨same, entries, x.1.trans y.1.symm⟩
    refine ⟨result.1, result.2.1, prof.trans (rel.profile.trans prof'.symm),
      cred.trans (rel.credential.trans cred'.symm), ?_, ?_, ?_⟩
    · intro i hi
      rw [eph, eph', rel.ephemeral i hi]
    · intro i hi
      rw [coins, coins', rel.signing i hi]
    · intro i hi
      by_cases e : i = id
      · exact e.symm ▸ result.2.2
      rw [slots i e, slots' i e, rel.slots i hi]
  · rename_i stopped
    rw [ite_eq_right (mt active.mpr stopped)] at y
    obtain ⟨rfl, rfl, rfl⟩ := x
    obtain ⟨rfl, rfl, rfl⟩ := y
    exact ⟨rfl, rfl, rel⟩

variable {g : Game Ω S A}

public theorem Agree.receive (rel : Agree g.server plan s u) (honest : HonestServer g plan)
    (x : g.server.receive s id packet = (s', reply, log))
    (y : g.server.receive u id packet = (u', reply', log')) :
    reply = reply' ∧ log = log' ∧ Agree g.server plan s' u' :=
  rel.step (honest.transition _ _ _ _ _ _ x) (honest.transition _ _ _ _ _ _ y)

end TlsAuthentication.Foundations.ReplayServer
