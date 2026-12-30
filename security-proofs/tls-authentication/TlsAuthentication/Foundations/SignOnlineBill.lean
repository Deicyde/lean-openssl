module

public import TlsAuthentication.Foundations.SignOnlineAddress
public import TlsAuthentication.Foundations.SignOnlineQuery
import all TlsAuthentication.Foundations.SignWireRead
import all TlsAuthentication.Foundations.Extract
import all TlsAuthentication.Foundations.ReplayCount

/-!
# Work bound for the complete online query schedule

Each query reuses the gates of one corresponding source round. Its new
fields may depend on the entire preceding challenge transcript. The final
answer can run two additional full network-size rounds. Every individual
gate address, output address, field count and empty half is charged.
-/

namespace TlsAuthentication.Foundations.Signatures.Order.Online
open Targets Circuit Authority Authority.Exact Authority.Extract Registers

variable {n : Nat} {q : Resources} {l : Limits} {Ω S : Type} {d : Deployment Ω S}
  {plan : ServicePlan S} {en : Enrollment Ω}

private def charge (c k : Nat) := (c+k)*(4*k+13)+12

private theorem grows (c k : Nat) (lo : 24 ≤ k) : charge c (k+1) ≤ 2*charge c k := by
  have enough : (c+k)*10 ≤ (c+k)*(4*k+13) := Nat.mul_le_mul_left _ (by omega)
  unfold charge
  rw [← Nat.add_assoc c k 1,show 4*(k+1)+13 = 4*k+13+4 by omega,
    Nat.succ_mul (c+k),Nat.mul_add (c+k) (4*k+13) 4]
  omega

private theorem growth (c x y : Nat) (base : x * charge c 24 ≤ y * 2^24)
    (low : 2^24 ≤ n) : x * charge c n.log2 ≤ y*n := by
  have nz : n ≠ 0 := by omega
  have ge := (Nat.le_log2 nz).mpr low
  have aux (j : Nat) : x * charge c (24+j) ≤ y * 2^(24+j) := by
    induction j with
    | zero => exact base
    | succ j ih =>
      rw [← Nat.add_assoc 24 j 1,Nat.pow_succ,← Nat.mul_assoc y]
      refine Nat.le_trans (Nat.mul_le_mul_left x (grows c _ (by omega))) ?_
      rw [Nat.mul_left_comm]
      omega
  have h := aux (n.log2-24)
  rw [Nat.add_sub_of_le ge] at h
  exact Nat.le_trans h (Nat.mul_le_mul_left _ (Nat.log2_self_le nz))

private theorem field_bill {r : Round} (pins : List Nat) (o : Outputs q)
    (low : 2^24 ≤ q.endpoint) (paid : r.size ≤ q.endpoint)
    {c : Nat} (capacity : 20 + 8*o.payload.length ≤ c) :
    8 * (o.compile r (clip q.endpoint pins)).size ≤
      64*r.size + q.endpoint + 8*charge c q.endpoint.log2 := by
  have net := network_charge low pins r paid
  have gates : r.code.length ≤ q.endpoint := by
    have h := ReplayTable.operands r.code
    unfold Round.size at paid
    omega
  have tag := output_charge low pins gates o.tag.toList
  have arg := output_charge low pins gates o.index
  have count := output_charge low pins gates o.count
  have pack := output_charge low pins gates (o.payload.flatMap Vector.toList)
  rw [Vector.length_toList] at tag
  rw [Replay.flat_length] at pack
  have len := o.indexWidth
  have cnt := o.countWidth
  have total := Nat.mul_le_mul_right (4*q.endpoint.log2+13)
    (by omega : 3 + o.index.length + o.count.length + 8*o.payload.length ≤ c + q.endpoint.log2)
  rw [Nat.add_mul,Nat.add_mul,Nat.add_mul] at total
  simp only [Round.size,Outputs.compile,Vector.toList_map,Registers.flat_map]
  unfold operands Round.size at net
  unfold charge
  omega

/-- The payload right half is reserved for the final instruction.
Earlier right halves are empty, exactly as in the actual scripts. -/
@[expose] public def blank : Round := ⟨[],#v[0,0,0],[],[],[]⟩

public structure Ask (q : Resources) where
  fields : Outputs q
  small : fields.payload.length ≤ 146
  pins : List Nat

@[expose] public def Ask.query (ask : Ask q) (r : Round) : Oracle.Instruction :=
  ⟨ask.fields.compile r (clip q.endpoint ask.pins),blank⟩

public theorem Ask.charge (ask : Ask q) (low : 2^24 ≤ q.endpoint)
    {r : Round} (paid : r.size ≤ q.endpoint) :
    8 * (ask.query r).size ≤ 64*r.size + 3*q.endpoint := by
  have len := ask.small
  have bound := field_bill (c := 1200) ask.pins ask.fields low paid (by omega)
  have fee := growth 1200 8 1 (by decide +kernel) low
  have empty : blank.size = 26 := by decide +kernel
  change 8*((ask.fields.compile r (clip q.endpoint ask.pins)).size + blank.size) ≤ _
  omega

public structure Output (l : Limits) (q : Resources) where
  source : Round
  price : source.size ≤ l.work
  fields : Outputs q
  pins : List Nat

@[expose] public def Output.result (out : Output l q) : Round :=
  out.fields.compile out.source (clip q.endpoint out.pins)

public theorem Output.charge (out : Output l q) (low : 2^24 ≤ q.endpoint)
    (room : l.work ≤ q.endpoint) :
    out.result.size ≤ 13*q.endpoint := by
  have len := out.fields.capacity
  have paid := Nat.le_trans out.price room
  have bound := field_bill (c := 525000) out.pins out.fields low paid (by omega)
  have fee := growth 525000 1 4 (by decide +kernel) low
  unfold result
  omega

@[expose] public def queries (ask : Nat → Ask q) (j : Nat) (rs : Program) :=
  rs.zipIdx j |>.map (fun p => (ask p.2).query p.1)

public theorem query_length (ask : Nat → Ask q) (j : Nat) (rs : Program) :
    (queries ask j rs).length = rs.length := by
  simp [queries]

public theorem round_bill (ask : Nat → Ask q) (low : 2^24 ≤ q.endpoint)
    (rs : Program) (price : ∀ r ∈ rs, r.size ≤ q.endpoint) (j : Nat) :
    8*((queries ask j rs).map Oracle.Instruction.size).sum ≤
      64*size rs + 3*(rs.length*q.endpoint) := by
  induction rs generalizing j with
  | nil => simp [queries,size]
  | cons r rs ih =>
    have eq : size (r :: rs) = r.size + size rs := rfl
    rw [eq]
    have cur := (ask j).charge low (r := r) (price r List.mem_cons_self)
    have rest := ih (fun s mem => price s (List.mem_cons_of_mem _ mem)) (j+1)
    have step : queries ask j (r :: rs) = (ask j).query r :: queries ask (j+1) rs := by
      simp only [queries,List.zipIdx_cons,List.map_cons]
    rw [step,List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul rs.length]
    omega

public theorem round_size {rs : Program} {r : Round} (mem : r ∈ rs) : r.size ≤ size rs := by
  induction rs with
  | nil => contradiction
  | cons s rs ih =>
    change r.size ≤ s.size + size rs
    rcases List.mem_cons.mp mem with rfl | tail
    · exact Nat.le_add_right _ _
    exact Nat.le_trans (ih tail) (Nat.le_add_left _ _)

public theorem query_bill (ask : Nat → Ask q) (low : 2^24 ≤ q.endpoint)
    (rs : Program) (price : size rs ≤ q.endpoint) (j : Nat) :
    8*((queries ask j rs).map Oracle.Instruction.size).sum ≤
      64*size rs + 3*(rs.length*q.endpoint) := by
  apply round_bill ask low rs _ j
  intro r mem
  apply Nat.le_trans _ price
  exact round_size mem

public structure Schedule (l : Limits) (q : Resources) where
  ask : Nat → Ask q
  left : Output l q
  right : Output l q

@[expose] public def Schedule.program (f : Schedule l q) (rs : Program) :
    Oracle.Player := ⟨queries f.ask 0 rs,⟨f.left.result,f.right.result⟩⟩

public theorem Schedule.eligible_program (f : Schedule l q)
    (cost : Adequate d plan en q) (rs : Program)
    (room : l.work ≤ q.endpoint) (depth : rs.length ≤ d.limits.rounds)
    (price : ∀ r ∈ rs, r.size ≤ q.endpoint)
    (bill : 64*size rs + 3*(rs.length*q.endpoint) + 208*q.endpoint ≤ 8*q.work) :
    Oracle.Eligible (q.limits d.limits.rounds) (f.program rs) := by
  have low : 2^24 ≤ q.endpoint := by have := cost.size.network; have := cost.traffic; omega
  have via := round_bill f.ask low rs price 0
  have left := f.left.charge low room
  have right := f.right.charge low room
  refine ⟨Nat.le_trans (Nat.le_of_eq (query_length f.ask 0 rs)) depth,?_⟩
  change ((queries f.ask 0 rs).map Oracle.Instruction.size).sum +
    (f.left.result.size + f.right.result.size) ≤ q.work
  omega

public theorem price_of_network (cost : Adequate d plan en q) (a : d.Attacker) :
    (∀ r ∈ a.val, r.size ≤ q.endpoint) ∧
    64*size a.val + 3*(a.val.length*q.endpoint) + 208*q.endpoint ≤ 8*q.work := by
  have room : d.limits.work ≤ q.endpoint := by have := cost.size.network; omega
  have net := Nat.le_trans a.property.2 room
  have depth := a.property.1
  have available := cost.simulation
  rw [Nat.mul_succ,Nat.mul_comm q.endpoint d.limits.rounds] at available
  have total := Nat.mul_le_mul_right q.endpoint depth
  have extra := Nat.mul_le_mul_right q.endpoint cost.depth
  refine ⟨?_,by omega⟩
  intro r mem
  exact Nat.le_trans (round_size mem) net

@[expose] public def Schedule.player (f : Schedule d.limits q) (a : d.Attacker) :
    Oracle.Player := ⟨queries f.ask 0 a.val,⟨f.left.result,f.right.result⟩⟩

public theorem Schedule.eligible (f : Schedule d.limits q)
    (cost : Adequate d plan en q) (a : d.Attacker) :
    Oracle.Eligible (q.limits d.limits.rounds) (f.player a) := by
  have room : d.limits.work ≤ q.endpoint := by have := cost.size.network; omega
  exact f.eligible_program cost a.val room a.property.1 (price_of_network cost a).1
    (price_of_network cost a).2

end TlsAuthentication.Foundations.Signatures.Order.Online
