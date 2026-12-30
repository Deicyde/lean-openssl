module

public import TlsAuthentication.Foundations.DrawSuffixTest
public import TlsAuthentication.Foundations.DrawWindowCount
import all TlsAuthentication.Foundations.Lookup
import all TlsAuthentication.Foundations.GeneratorProbe

/-! # Total work for both requests, the scan, the register reset and the test -/

namespace TlsAuthentication.Foundations.Generator.Suffix
open Targets Composition Circuit Authority.Lookup

variable {Ω S : Type} {d : Deployment Ω S} {plan : ServicePlan S} {en : Enrollment Ω}
  {q : Resources}

@[expose] public def charge (cap n : Nat) :=
  1350 + addressCost (2*(count cap+3+n)) (count cap+11*cap+8195+n)

public theorem charge_mono {n m : Nat} (cap : Nat) (le : n ≤ m) :
    charge cap n ≤ charge cap m :=
  Nat.add_le_add_left (addressCost_mono (by omega) (by omega)) _

private theorem bounded (env : Conditional.Environment d plan en q) (code : Code) :
    Uses (compile (offset plan en) q.endpoint code)
      (count q.endpoint+11*q.endpoint+8195+code.length) := by
  obtain ⟨u,hu⟩ := d.law.exists_support
  have room := env.cost.size.material u hu
  have len := (ServiceMass.tape_uniform env.coins).1 u hu
  have head := Probe.header_bound (ServiceMass.width plan en)
  have addr : ∀ i ∈ pins, i < 1082 := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hi
    have := List.mem_range.mp hj
    omega
  refine Uses.append (Uses.append ((locate_uses _ _).weaken ?_) ?_)
    ((rewire_uses addr 0 code).weaken (by omega))
  · unfold offset
    omega
  · intro p hp
    simp [reset] at hp
    rcases hp with rfl | rfl | rfl <;> simp <;> omega

public theorem fits (env : Conditional.Environment d plan en q) {code : Code}
    (room : charge q.endpoint code.length ≤ q.work) :
    Oracle.Eligible q.generator (player (check (offset plan en) q.endpoint code)) := by
  have paid : indicesSize ((compile (offset plan en) q.endpoint code).flatMap fun g => [g.1,g.2]) ≤
      addressCost (2*(count q.endpoint+3+code.length))
        (count q.endpoint+11*q.endpoint+8195+code.length) := by
    apply cost_le
    · rw [operand_length,compile,List.length_append,List.length_append,locate_length,
        rewire_length,show reset.length = 3 by rfl]
    · intro i hi
      obtain ⟨p,mem,addr⟩ := List.mem_flatMap.mp hi
      have uses := bounded env code p mem
      simp only [List.mem_cons,List.not_mem_nil,or_false] at addr
      rcases addr with rfl | rfl <;> omega
  have zeros : indicesSize (#v[0,0,0] : Vector Nat 3).toList = 14 := rfl
  have empty : indicesSize [] = 3 := rfl
  apply eligible env
  simp only [check,Oracle.Instruction.size,Round.size,zeros,empty,List.flatMap_nil]
  unfold charge at room
  omega

end TlsAuthentication.Foundations.Generator.Suffix
