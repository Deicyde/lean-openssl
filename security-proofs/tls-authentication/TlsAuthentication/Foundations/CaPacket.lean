module

public import TlsAuthentication.Foundations.CaPacketTrial
public import TlsAuthentication.Foundations.CaPath
import all TlsAuthentication.Foundations.SessionUnion
import all tls.Wire.Presentation
import all tls.Wire.PresentationTheorems

/-!
# Applying variable-offset extraction to the original authority law

Each trial fixes the replay layout and the source of its 14 selector
bits before drawing the enrollment. The address and the bytes at that
address can both vary with enrollment. A single CA charge covers all
offsets picked by that trial.
-/

namespace TlsAuthentication.Foundations.Authority.Packet
open Targets Circuit Extract Spec.TlsConn Spec.Tlsext

variable {Ω S : Type} {d : Deployment Ω S} {plan : ServicePlan S}
  {en : Enrollment Ω} {q : Resources} {e : Advantages} {a : d.Attacker}

@[expose] public def Trial.Hit (d : Deployment Ω S) (en : Enrollment Ω)
    (t : Trial d.limits) (u : Ω) :=
  (en.book u).Forgery (t.select (authorityInput d.game en.book u))

public theorem Trial.win (env : Conditional.Environment d plan en q)
    (t : Trial d.limits) {u : Ω} (hu : d.law.support u) (hit : Trial.Hit d en t u) :
    Cut.Wins d en (t.player q) u := by
  have bound := env.cost.size.material u hu
  unfold Cut.Wins
  rw [t.run q _ (by omega) hit.nonempty]
  exact hit

public theorem hit_bound (env : Conditional.Environment d plan en q)
    (ca : AuthorityIntegrity d.game en.book (q.limits 0) e.authority)
    (t : Advice d → Trial d.limits) :
    d.law.probability (fun u => Trial.Hit d en (t (advice d plan u)) u) ≤ e.authority :=
  sampled_bound (q := q) (e := e) env.registry env.coins ca (fun z => (t z).player q)
    (fun z => (t z).eligible env.cost) _ (fun _ hu h => Trial.win env _ hu h)

/-- Measure only the selected output fields from fresh denied captures.
Different advice values can use different layouts, rounds and offsets. -/
public theorem selected_bound (env : Conditional.Environment d plan en q)
    (ca : AuthorityIntegrity d.game en.book (q.limits 0) e.authority)
    (a : d.Attacker) (m : Nat) (trials : Nat → Advice d → Trial d.limits) :
    d.law.probability (fun u =>
      let z := advice d plan u
      ∃ body key, Cut.Source d plan q a z u body key ∧
        ∃ j, j < m ∧
          (trials j z).select (authorityInput d.game en.book u) = Cut.select (en.book u) (d.publicInput u).epoch body)
      ≤ (m : Rat) * e.authority := by
  have paid := d.law.union_bound m
    (fun j u => Trial.Hit d en (trials j (advice d plan u)) u) e.authority
    (fun j _ => hit_bound (e := e) env ca (trials j))
  refine Rat.le_trans ?_ paid
  apply Origins.event_le
  rintro u hu ⟨body,key,src,j,lt,eq⟩
  refine ⟨j,lt,?_⟩
  unfold Trial.Hit
  rw [eq]
  exact (src.new_edge env hu).2.2.1

public theorem prefix_field {xs ys : Bytes} {i : Nat} (pre : xs <+: ys)
    (ok : candidateAt xs i ≠ []) : candidateAt ys i = candidateAt xs i := by
  obtain ⟨tail,rfl⟩ := pre
  unfold candidateAt at ok ⊢
  cases h : Codec.decode (α := Vec UInt8 0 (2^24-1)) (xs.drop i) with
  | none => rw [h] at ok; exact (ok rfl).elim
  | some pair =>
    obtain ⟨field,rest⟩ := pair
    have eq : Codec.encode field ++ rest = xs.drop i :=
      (LawfulCodec.decode_eq_some_iff _ _ _).mp h
    have fits : i ≤ xs.length := by
      by_cases inside : i ≤ xs.length
      · exact inside
      rw [List.drop_eq_nil_of_le (by omega)] at eq
      exact (LawfulCodec.encode_ne_nil field (List.append_eq_nil_iff.mp eq).1).elim
    have ex : Codec.decode (xs.drop i ++ tail) = some (field,rest ++ tail) := by
      apply (LawfulCodec.decode_eq_some_iff _ _ _).mpr
      rw [← eq,List.append_assoc]
    rw [List.drop_append_of_le_length fits,ex]

/-- Specialization to the bytes actually emitted, including the
data-dependent count. The chosen window can begin mid-packet. -/
public theorem network_bound (env : Conditional.Environment d plan en q)
    (ca : AuthorityIntegrity d.game en.book (q.limits 0) e.authority)
    (a : d.Attacker) (r : Round) (mem : r ∈ a.val)
    (layout : Advice d → List Nat) (base : Advice d → Nat) (replies : Ω → Bits)
    (offset : Advice d → Offset) :
    d.law.probability (fun u =>
      let z := advice d plan u
      let pub := initialBits (d.publicInput u)
      let bits := gates (pub ++ replies u) r.code
      Exact.tape (layout z) (authorityInput d.game en.book u) = pub ++ replies u ∧ (en.book u).Forgery
        (candidateAt (((Oracle.payload bits r).drop (base z)).take 16384)
          (readNat bits (offset z).toList))) ≤ e.authority := by
  let trial := fun z => (⟨r,layout z,r.packet.drop (base z),offset z,
    Nat.le_trans (Exact.round_le mem) a.property.2⟩ : Trial d.limits)
  have paid := hit_bound (e := e) env ca trial
  refine Rat.le_trans ?_ paid
  apply Origins.event_le
  intro u _ hit
  let z := advice d plan u
  let bits := gates (initialBits (d.publicInput u) ++ replies u) r.code
  have pre : ((Oracle.payload bits r).drop (base z)).take 16384 <+:
      ((r.packet.drop (base z)).map (Replay.byte bits)).take 16384 := by
    have small : Oracle.payload bits r <+: r.packet.map (Replay.byte bits) := by
      unfold Oracle.payload
      rw [List.map_take]
      exact List.take_prefix _ _
    rw [List.map_drop]
    apply List.prefix_iff_getElem?.mpr
    intro i hi
    have h := hi
    rw [List.length_take,List.length_drop] at h
    rw [List.getElem?_take_of_lt (by omega : i < 16384),List.getElem?_drop,
      List.getElem_take,List.getElem_drop]
    exact List.prefix_iff_getElem?.mp small _ (by omega)
  unfold Trial.Hit Trial.select
  dsimp only [trial]
  rw [hit.1]
  have eq := prefix_field (i := readNat bits (offset z).toList) pre hit.2.nonempty
  change (en.book u).Forgery (candidateAt (((r.packet.drop (base z)).map
    (Replay.byte bits)).take 16384) (readNat bits (offset z).toList))
  rw [eq]
  exact hit.2

end TlsAuthentication.Foundations.Authority.Packet
