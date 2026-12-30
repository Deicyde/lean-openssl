module

public import TlsAuthentication.Foundations.CaFeedDecision
import all TlsAuthentication.Foundations.SessionUnion
import all TlsAuthentication.Foundations.Service
import all TlsAuthentication.Foundations.Resources
import all TlsAuthentication.Foundations.Randomness
import all TlsAuthentication.Foundations.SignServiceCircuits
import all TlsAuthentication.Targets.Game
import all TlsAuthentication.Targets.Adversary

/-! # A CA player using the first computed service directive

The public width, destination and transmitted length are fixed within a
part. The constants may differ across parts. No assumption is made that
a given program sends to the service first or that all rows allow these
two-read decisions.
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
  {first : Code} {p : PublicInput} {round : Round} {tail : Program}
  {u : Ω} {id k w : Nat} {rest : Bits} {packet : Bytes} {choose : Cost.Code}
  {pins : List Nat} {v : Observation}

@[expose] public def FirstField (L : Layout d plan q a z) (en : Enrollment Ω) (i : Nat)
    (P : Ω → Prop) :=
  ∃ round tail w id k, a.val = round :: tail ∧ w ≤ q.endpoint ∧ id < plan.slots ∧
    (∀ u : FieldRow L en i P, FirstRequest (d.publicInput u.val) round w id k) ∧
    ∀ f ∈ bytes (L.width i) (fun u : FieldRow L en i P => AnswerBytes u),
      TwoReads d plan en round id Subtype.val f

public theorem first_wired (env : Conditional.Environment d plan en q)
    (ok : Uniform d plan en codes) (read : FirstField L en i P) :
    Wired codes L en i P := by
  obtain ⟨round,tail,w,id,k,head,width,live,first,read⟩ := read
  obtain ⟨choice,_,run⟩ := first_directive env
  obtain ⟨cost,execute⟩ := run a round tail head w id k width live
  refine ⟨(routeCode round choice w id k).gates,by omega,?_⟩
  rw [ok.columns env]
  intro f hf
  exact two_reads first (fun u => (execute u.val u.property.1 (first u)).1) (read _ hf)

public theorem first_player (env : Conditional.Environment d plan en q)
    (read : FirstField L en i P) :
    ∃ player, Oracle.Eligible (q.limits 0) player ∧
      ∀ u, d.law.support u → Field L en i u → P u → Cut.Wins d en player u := by
  obtain ⟨_,_,ok⟩ := components_exist env
  exact ok.measured_player env (first_wired env ok read)

public theorem first_mass (env : Conditional.Environment d plan en q)
    (ca : AuthorityIntegrity d.game en.book (q.limits 0) e.authority)
    (read : FirstField L en i P) :
    d.law.probability (fun u => Field L en i u ∧ P u) ≤ e.authority := by
  obtain ⟨p,eligible,works⟩ := first_player env read
  exact Rat.le_trans (Origins.event_le d.law (fun u hu h => works u hu h.1 h.2)) (ca p eligible)

public theorem wire_after_request (cost : Adequate d plan en q)
    (head : a.val = round :: tail) (width : w ≤ q.endpoint) (small : choose.size ≤ q.endpoint)
    {later : List Fragment} (ok : ∀ f ∈ later, Fragment.valid q.endpoint f)
    (calls : callCount later ≤ 14) (extra : extraCost later ≤ 3*q.endpoint)
    (read : Simple (fun u : FieldRow L en i P => gates (ChallengeBits u)
        (later.foldl Fragment.attach (routeCode round choose w id k).gates))
      (bytes (L.width i) (result codes)) 2) :
    Wired codes L en i P := by
  have low := cost.traffic
  have high := cost.size.network
  have bound := (initial_capacity head []).1
  apply wired_calls cost (steps := feedCalls round choose w id k ++ later)
  · intro f hf
    rcases List.mem_append.mp hf with early | late
    · exact feed_valid (by omega) width (by omega) small f early
    exact ok f late
  · simp only [callCount,List.map_append,List.sum_append] at calls ⊢
    have two : ((feedCalls round choose w id k).map Fragment.calls).sum = 2 := rfl
    omega
  · simp only [extraCost,List.map_append,List.sum_append] at extra ⊢
    have free : ((feedCalls round choose w id k).map Fragment.extra).sum = 0 := rfl
    omega
  rw [assembleCalls,List.foldl_append]
  exact read

end TlsAuthentication.Foundations.Authority.Machine
