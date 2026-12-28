module

public import TlsAuthentication.Foundations.ShareExactSelected
public import TlsAuthentication.Foundations.SessionProductExpand
import all TlsAuthentication.Foundations.Channel
import all tls.KeySchedule

/-!
# Matching the mixed exchange to the schedule game

Both players operate on the same session product. In the ideal exchange
the bytes presented to the extraction player are precisely the real
schedule key. The schedule player does not receive that key as advice.
-/
namespace TlsAuthentication.Foundations.Origins.ShareExact
open Targets Composition Spec.TlsConn Spec.Tlsext Spec.Tls13 Channel SessionProduct
attribute [local irreducible] exchange

variable {Ω S : Type} {d : Deployment Ω S} {plan : ServicePlan S} {en : Enrollment Ω}
  {q : Resources} {n i off : Nat} {s : Suite} {g : NamedGroup}

public theorem digest_room (space : scheduleWidth s ≤ n) : s.hash.L ≤ n :=
  Nat.le_trans (Nat.le_add_right _ _) space

variable (coins : IndependentCoins d plan en) (width : 32 ≤ q.draws)
  (lt : i < plan.slots) (fit : off + clientWidth g ≤ q.draws)
  (offer : Offered s) (supported : g ∈ supportedGroups) (space : scheduleWidth s ≤ n)
  (choose : Advice d → EligiblePlayer (q.limits 0)) (expand : Compiler Ω (q.limits 16))

/-- Instantiate the original session branch with both concrete challenges. -/
@[expose] public def channel (coins : IndependentCoins d plan en) (width : 32 ≤ q.draws)
    (lt : i < plan.slots) (fit : off + clientWidth g ≤ q.draws)
    (offer : Offered s) (supported : g ∈ supportedGroups) (space : scheduleWidth s ≤ n)
    (choose : Advice d → EligiblePlayer (q.limits 0)) (expand : Compiler Ω (q.limits 16)) :
    Branch (law d.law q n) q :=
  SessionProduct.branch d.law q n s offer g supported
    (challenge coins width lt fit (digest_room space) choose) space expand

public theorem channel_success {x : Draw Ω} (hx : (law d.law q n).support x) (ideal : Bool) :
    let b := channel coins width lt fit offer supported space choose expand
    Success plan en i off s g choose ideal x ↔ ¬ b.failure x ∧ b.extracted ideal x := by
  have head := (challenge_parts coins width lt fit (digest_room space) choose hx).1
  dsimp only [channel, SessionProduct.branch, Branch.failure, Branch.extracted]
  rw [head]
  exact success_event coins width lt fit (digest_room space) choose ideal hx

public theorem schedule_key {x : Draw Ω} (hx : (law d.law q n).support x) :
    let b := channel coins width lt fit offer supported space choose expand
    ∃ key : s.hash.Digest,
      fixed s.hash.L ((b.expand.tape x).take s.hash.L) = some key ∧
      key.toList = (b.exchange.tape x).drop (clientWidth g + serverWidth g) ∧
      key.toList = (reserve x).take s.hash.L := by
  have tail := (challenge_parts coins width lt fit (digest_room space) choose hx).2.1
  have align := schedule_head d.law q n s space expand x
  have len := ((SessionProduct.support d.law q n x).mp hx).2.1
  have digestLen : ((reserve x).take s.hash.L).length = s.hash.L := by
    rw [List.length_take,len,Nat.min_eq_left (digest_room space)]
  dsimp only [channel,SessionProduct.branch]
  rw [tail,align]
  change ∃ key : s.hash.Digest, fixed s.hash.L ((reserve x).take s.hash.L) = some key ∧ _
  unfold fixed
  rw [dite_eq_left digestLen]
  refine ⟨_,rfl,?_,?_⟩ <;> rw [Vector.toList_mk, List.toList_toArray]

/-- A schedule simulator can reason directly about the shared digest
and the two public shares. Their derivation and the equality of keys are
discharged before the simulator sees the schedule query transcript. -/
public theorem aligned_tests {x : Draw Ω} (hx : (law d.law q n).support x)
    (hit : Success plan en i off s g choose true x) :
    let b := channel coins width lt fit offer supported space choose expand
    ∃ (client server raw : Bytes) (key : s.hash.Digest),
      exchange g (input d i off g x) = some (client,server,raw) ∧
      accepts (choose (advice d plan en i off s g x)).val client server key.toList ∧
      key.toList = (b.exchange.tape x).drop (clientWidth g + serverWidth g) ∧
      ∀ ideal, b.expanded ideal x ↔
        Oracle.guess (Oracle.run (expand (outside 0 (scheduleWidth s) x)).val []
          (expandStep s key ideal) {coins := (slice 0 (scheduleWidth s) x).drop s.hash.L}).2 := by
  obtain ⟨key,parsed,same,eq⟩ := schedule_key coins width lt fit offer supported space choose expand hx
  obtain ⟨client,server,raw,done,win⟩ := hit
  refine ⟨client,server,raw,key,done,by rw [eq]; exact win,same,?_⟩
  intro ideal
  change expandGuess s (expand (outside 0 (scheduleWidth s) x)).val ideal
    (slice 0 (scheduleWidth s) x) ↔ _
  change fixed s.hash.L ((slice 0 (scheduleWidth s) x).take s.hash.L) = some key at parsed
  unfold expandGuess
  rw [parsed]

end TlsAuthentication.Foundations.Origins.ShareExact
