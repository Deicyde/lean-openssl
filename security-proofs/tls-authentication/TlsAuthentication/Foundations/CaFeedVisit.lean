module

public import TlsAuthentication.Foundations.SignServiceRouting
public import TlsAuthentication.Foundations.Traffic
import all TlsAuthentication.Foundations.SignServiceTrace
import all TlsAuthentication.Foundations.Randomness
import all TlsAuthentication.Targets.Adversary
import all TlsAuthentication.Targets.Game

/-!
# The first server request of an authority replay

A server command in the initial network round necessarily appears on
the service path. Its slot is empty because no earlier packet has been
processed. The claim holds before consulting any client result.
-/

namespace TlsAuthentication.Foundations.Authority.Machine
open Targets Experiment Circuit Signatures.Order

variable {Ω S : Type} {d : Deployment Ω S} {a : d.Attacker} {u : Ω}
  {round : Round} {rest : Program}

public theorem initial_visit (plan : ServicePlan S) (v : Observation)
    (head : a.val = round :: rest)
    (tag : readNat (gates (initialBits (d.publicInput u)) round.code) round.tag.toList = 5) :
    let regs := gates (initialBits (d.publicInput u)) round.code
    (readNat regs round.argument,{},Oracle.payload regs round) ∈
      ServiceRun.actualVisits d plan a u v := by
  let regs := gates (initialBits (d.publicInput u)) round.code
  have script : d.game.script a u =
      Script.server (readNat regs round.argument) (Oracle.payload regs round)
        (fun bs => Circuit.run (d.publicInput u) rest (initialBits (d.publicInput u) ++ octets bs)) := by
    change Circuit.run (d.publicInput u) a.val (initialBits (d.publicInput u)) = _
    rw [head,Circuit.run]
    dsimp only
    rw [tag]
    rfl
  simp only [ServiceRun.actualVisits,script,ServiceRun.serviceRows,List.map_cons,
    ServiceRun.visits]
  exact List.mem_cons_self

/-- The packet length bound holds for every register valuation, including
the one obtained on the initial public input. -/
public theorem initial_capacity (head : a.val = round :: rest) (regs : Bits) :
    round.size ≤ d.limits.work ∧ (Oracle.payload regs round).length ≤ d.limits.work / 24 := by
  have paid := a.property.2
  have space := packet_capacity a.property
  rw [head,Circuit.size,List.map_cons,List.sum_cons] at paid
  rw [head,packetCapacity,List.map_cons,List.sum_cons] at space
  rw [Oracle.payload,List.length_map,List.length_take]
  omega

public theorem initial_budget (u : Ω) (head : a.val = round :: rest) :
    round.size ≤ d.limits.work ∧
      (Oracle.payload (gates (initialBits (d.publicInput u)) round.code) round).length ≤
        d.limits.work := by
  obtain ⟨paid,space⟩ := initial_capacity head (gates (initialBits (d.publicInput u)) round.code)
  exact ⟨paid,Nat.le_trans space (Nat.div_le_self _ _)⟩

end TlsAuthentication.Foundations.Authority.Machine
