module

public import TlsAuthentication.Foundations.CaGateAnswer
import all TlsAuthentication.Foundations.Randomness
import all TlsAuthentication.Foundations.SessionUnion

/-! # Authority players using the measured price of the replay

Every call in a program has fixed pins. Each output bit may use a
depth-two decision on the resulting registers. The program receives
the ordinary challenge alone. The index, layout and wiring are fixed
before seeing that challenge.
-/

namespace TlsAuthentication.Foundations.Authority.Machine
open Targets Composition Experiment Circuit Spec.TlsConn Spec.Tlsext Signatures.Order
open BitsTest
open Cut (binAt)
variable {Ω S : Type} {d : Deployment Ω S} {plan : ServicePlan S} {en : Enrollment Ω}
  {q : Resources} {a : d.Attacker} {z : Advice d} {codes : Components}
  {r : Recorder} {i depth base count : Nat} {e : Advantages}
  {L : Layout d plan q a z} {P : Ω → Prop}
open Packet.Fragments (fee)
open Lookup (Code)
variable {n width : Nat} {A : Type} {input : A → Bits} {ans : A → Bytes}
  {first : Code}

@[expose] public def Wired (codes : Components) (L : Layout d plan q a z) (en : Enrollment Ω)
    (i : Nat) (P : Ω → Prop) :=
  ∃ first : Code, fee first ≤ 53*q.endpoint ∧
    Simple (fun u : FieldRow L en i P => gates (ChallengeBits u) first)
      (bytes (L.width i) (result codes)) 2

public theorem wired_calls (cost : Adequate d plan en q) {steps : List Fragment}
    (ok : ∀ f ∈ steps, Fragment.valid q.endpoint f)
    (calls : callCount steps ≤ 16) (extra : extraCost steps ≤ 3*q.endpoint)
    (read : Simple (fun u : FieldRow L en i P => gates (ChallengeBits u) (assembleCalls steps))
      (bytes (L.width i) (result codes)) 2) :
    Wired codes L en i P := by
  have low := cost.traffic
  have size := cost.size.network
  exact ⟨_,calls_price (by omega) ok calls extra,read⟩

public theorem Uniform.measured_player (ok : Uniform d plan en codes)
    (env : Conditional.Environment d plan en q) (wired : Wired codes L en i P) :
    ∃ player, Oracle.Eligible (q.limits 0) player ∧
      ∀ u, d.law.support u → Field L en i u → P u → Cut.Wins d en player u := by
  obtain ⟨first,paid,read⟩ := wired
  rw [ok.columns env] at read
  have inputs (u : FieldRow L en i P) : (ChallengeBits u).length ≤ q.endpoint :=
    Nat.le_trans (Nat.le_add_right _ _) (env.cost.size.material u.val u.property.1)
  have lengths (u : FieldRow L en i P) : (AnswerBytes u).length ≤ L.width i :=
    u.property.2.1.2
  obtain ⟨op,cost,right⟩ := measured_answer env (L.short i) inputs lengths paid read
  refine ⟨⟨[],op⟩,⟨Nat.le_refl _,by change 0 + op.size ≤ q.work; rwa [Nat.zero_add]⟩,?_⟩
  intro u hu field inside
  let row : FieldRow L en i P := ⟨u,hu,field,inside⟩
  change (en.book u).Forgery (Oracle.eval op (ChallengeBits row)).left
  rw [right]
  exact field.1.win env hu

/-- The precise and worst-case pricing methods can be mixed between parts. -/
@[expose] public def Wiring (codes : Components) (L : Layout d plan q a z) (en : Enrollment Ω)
    (i count : Nat) :=
  ∃ parts, Divides L en i count parts ∧
    ∀ j, j < count → Wired codes L en i (parts j) ∨ ¬ Obstruction L en i (parts j)

public theorem Uniform.not_demanding (ok : Uniform d plan en codes)
    (env : Conditional.Environment d plan en q)
    (ca : AuthorityIntegrity d.game en.book (q.limits 0) e.authority)
    (wired : Wiring codes L en i count) :
    ¬ Demanding L en e count i depth base := by
  rintro ⟨_,heavy⟩
  obtain ⟨parts,all,ready⟩ := wired
  obtain ⟨j,hj,over,hard,_⟩ := heavy parts all
  obtain ⟨player,eligible,won⟩ := ok.measured_player env ((ready j hj).resolve_right
    (fun h => h hard))
  exact Rat.not_le.mpr over
    (Rat.le_trans (Origins.event_le d.law (fun u hu h => won u hu h.1 h.2)) (ca player eligible))

public theorem authorization_from_wiring (env : Conditional.Environment d plan en q)
    (errors : e.Nonnegative)
    (ca : AuthorityIntegrity d.game en.book (q.limits 0) e.authority)
    (v : VerifiedImplementation d.address) (hr : Recording d r)
    (build : ∀ codes : Components, codes.Fits q.endpoint → Uniform d plan en codes →
      ∀ a z, Cut.Large d plan en q e a z →
        (∀ i, i < 364 → Wiring codes (ranked env a z) en i 45) ∨
        (∀ i, i < 921 → Wiring codes (shortBins env a z) en i 17)) :
    d.game.AuthorizationBound r (budget d v plan q e) := by
  rcases authorization_or_positions env errors ca v hr with done |
    ⟨a,z,many,⟨i,hi,ranks⟩,j,hj,bins⟩
  · exact done
  obtain ⟨codes,price,ok⟩ := components_exist env
  rcases build codes price ok a z many with first | second
  · exact (ok.not_demanding env ca (first i hi) ranks).elim
  exact (ok.not_demanding env ca (second j hj) bins).elim

end TlsAuthentication.Foundations.Authority.Machine
