module

public import TlsAuthentication.Foundations.CaSourceBound
import all TlsAuthentication.Foundations.SessionUnion

/-! # Certificate fragments in emitted network packets

Slice the actual variable-length payload of each chosen round. Interior
slices end before the actual byte count. The last slice may be short.
Each round has its own history, with enrollment-dependent disclosures.
The replay fixes the wiring and slice boundaries before the sample.
-/

namespace TlsAuthentication.Foundations.Authority.Packet.Fragments
open Targets Circuit Extract Spec.TlsConn

variable {Ω S : Type} {d : Deployment Ω S} {plan : ServicePlan S} {en : Enrollment Ω}
  {q : Resources} {e : Advantages} {a : d.Attacker} {u : Ω}

public structure Slice (a : d.Attacker) where
  round : Round
  member : round ∈ a.val
  layout : List Nat
  start : Nat
  width : Nat

public structure Packets (a : d.Attacker) where
  earlier : List (Slice a)
  last : Slice a
  ordered : List.Sublist ((earlier ++ [last]).map Slice.round) a.val

@[expose] public def Slice.trial (p : Slice a) : Trial d.limits :=
  ⟨p.round,p.layout,(p.round.packet.drop p.start).take p.width,Vector.replicate 14 0,
    Nat.le_trans (Exact.round_le p.member) a.property.2⟩

@[expose] public def Packets.schedule (ps : Packets a) : Schedule d.limits where
  earlier := ps.earlier.map Slice.trial
  last := ps.last.trial
  cost := by
    apply from_attacker (a := a)
    have h := ps.ordered
    simp only [List.map_append,List.map_cons,List.map_nil,List.map_map] at h ⊢
    exact h

@[expose] public def Slice.registers (p : Slice a) (u : Ω) (rs : List Reply) :=
  gates (initialBits (d.publicInput u) ++ rs.flatMap (Reply.bits d u)) p.round.code

@[expose] public def Slice.bytes (p : Slice a) (u : Ω) (rs : List Reply) :=
  ((Oracle.payload (p.registers u rs) p.round).drop p.start).take p.width

@[expose] public def Slice.full (p : Slice a) (u : Ω) (rs : List Reply) : Prop :=
  p.start + p.width ≤ readNat (p.registers u rs) p.round.count

private theorem read (p : Slice a) (rs : List Reply)
    (same : historyLayout d en u rs = p.layout) :
    p.bytes u rs = (chunk (authorityInput d.game en.book u) p.trial).take
      (readNat (p.registers u rs) p.round.count - p.start) := by
  have tape : Exact.tape p.layout (authorityInput d.game en.book u) =
      initialBits (d.publicInput u) ++ rs.flatMap (Reply.bits d u) :=
    same ▸ layout_read d en u rs
  simp only [Slice.bytes,Oracle.payload,chunk,Slice.trial,tape,Slice.registers,
    List.map_take,List.map_drop,List.drop_take,List.take_take,Nat.min_comm]
  rfl

private theorem joined (xs : List (Slice a)) (hist : Slice a → List Reply)
    (ok : ∀ p ∈ xs, historyLayout d en u (hist p) = p.layout ∧ p.full u (hist p)) :
    xs.flatMap (fun p => p.bytes u (hist p)) =
      (xs.map Slice.trial).flatMap (chunk (authorityInput d.game en.book u)) := by
  induction xs with
  | nil => rfl
  | cons p ps ih =>
    obtain ⟨same,whole⟩ := ok p List.mem_cons_self
    have len : (chunk (authorityInput d.game en.book u) p.trial).length ≤ p.width := by
      simp [chunk,Slice.trial]
      exact Nat.min_le_left _ _
    unfold Slice.full at whole
    rw [List.map_cons,List.flatMap_cons,List.flatMap_cons,ih
      (fun q m => ok q (List.mem_cons_of_mem _ m)),read p _ same,
      List.take_of_length_le (by omega)]

/-- These histories can vary with the enrollment. They are existential
witnesses to membership in the event, never advice for the CA player. -/
@[expose] public def Packets.supplies (ps : Packets a) (en : Enrollment Ω)
    (u : Ω) (body : Bytes) : Prop :=
  ∃ hist : Slice a → List Reply,
    (∀ p ∈ ps.earlier, historyLayout d en u (hist p) = p.layout ∧ p.full u (hist p)) ∧
    historyLayout d en u (hist ps.last) = ps.last.layout ∧
    body <+: (ps.earlier ++ [ps.last]).flatMap (fun p => p.bytes u (hist p))

public theorem Packets.read {ps : Packets a} {body : Bytes} (supplied : ps.supplies en u body) :
    body <+: ps.schedule.body (authorityInput d.game en.book u) := by
  obtain ⟨hist,ok,last,pre⟩ := supplied
  refine pre.trans ?_
  simp only [Schedule.body,schedule,List.flatMap_append,List.flatMap_cons,
    List.flatMap_nil,List.append_nil,joined _ hist ok]
  apply (List.prefix_append_right_inj _).mpr
  rw [Fragments.read _ _ last]
  exact List.take_prefix _ _

/-- Even a single certificate spread across these packets is covered.
It need not have appeared in a successful connection. The length header
may cross a boundary and the offset may vary with the sample. -/
public theorem any_field_bound (env : Conditional.Environment d plan en q)
    (ca : AuthorityIntegrity d.game en.book (q.limits 0) e.authority)
    (a : d.Attacker) (ps : Advice d → Packets a) :
    d.law.probability (fun u => ∃ window : Bytes, window.length ≤ 16384 ∧
      (ps (advice d plan u)).supplies en u window ∧
      ∃ j, j < window.length ∧ (en.book u).Forgery (candidateAt window j)) ≤ e.issuance := by
  let s := fun z => (ps z).schedule
  have paid := d.law.union_bound 16384 (fun j u => (en.book u).Forgery
    (((s (advice d plan u)).atIndex j).field (authorityInput d.game en.book u)))
    e.authority (fun j _ => field_bound (e := e) env ca (fun z => (s z).atIndex j))
  refine Rat.le_trans ?_ paid
  apply Origins.event_le
  rintro u _ ⟨window,len,supplied,j,lt,hit⟩
  have small := Nat.lt_of_lt_of_le lt len
  have pre := List.prefix_take_iff.mpr ⟨Packets.read supplied,len⟩
  refine ⟨j,small,?_⟩
  rw [Schedule.fixed _ small]
  exact (prefix_field pre hit.nonempty).symm ▸ hit

/-- No extra CA loss for the number of packets, histories, or fragments.
Only the original 16,384 field offsets consume the issuance allowance. -/
public theorem packets_bound (env : Conditional.Environment d plan en q)
    (ca : AuthorityIntegrity d.game en.book (q.limits 0) e.authority)
    (a : d.Attacker) (ps : Advice d → Packets a) :
    d.law.probability (fun u => ∃ body key,
      Cut.Source d plan q a (advice d plan u) u body key ∧
      (ps (advice d plan u)).supplies en u body) ≤ e.issuance := by
  refine Rat.le_trans ?_ (any_field_bound (e := e) env ca a ps)
  apply Origins.event_le
  rintro u hu ⟨body,key,src,supplied⟩
  obtain ⟨len,⟨_,j,lt,eq⟩,hit,_⟩ := src.new_edge env hu
  exact ⟨body,len,supplied,j,lt,by rw [eq]; exact hit⟩

end TlsAuthentication.Foundations.Authority.Packet.Fragments
