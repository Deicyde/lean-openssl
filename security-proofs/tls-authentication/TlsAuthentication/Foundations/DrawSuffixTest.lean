module

public import TlsAuthentication.Foundations.DrawSuffixRead
public import TlsAuthentication.Foundations.ServiceMassCount
import all TlsAuthentication.Foundations.GeneratorProbe
import all TlsAuthentication.Foundations.GeneratorMatchWire
import all TlsAuthentication.Foundations.LookupProjectWire
import all TlsAuthentication.Foundations.Lookup

/-!
# Compiling a nonce predicate independently of enrollment encoding length

Only the length of the service tape is constant. Its contents and the
entire public and credential prefix may vary. The projection reads the
success flag, length and all nonce bits. Missing virtual pins are zero.
-/

namespace TlsAuthentication.Foundations.Generator.Suffix
open Targets Composition Circuit Authority.Lookup

variable {Ω S : Type} {d : Deployment Ω S} {plan : ServicePlan S} {en : Enrollment Ω}
  {q : Resources} {u : Ω} {aux : Bits} {bs : Bytes} {cap skip : Nat}

@[expose] public def reset : Code := [(0,0),(0,1),(0,0)]

@[expose] public def pins : List Nat := (List.range 270).map fun i => 1+4*i

@[expose] public def compile (skip cap : Nat) (code : Code) : Code :=
  locate skip cap ++ reset ++ rewire pins 0 code

@[expose] public def check (skip cap : Nat) (code : Code) : Oracle.Instruction :=
  ⟨⟨compile skip cap code,#v[0,0,0],[],[],[]⟩,⟨[],#v[0,0,0],[],[],[]⟩⟩

@[expose] public def Accept (code : Code) (bs : Bytes) :=
  wire (gates (true :: octets bs) code) 0 = true

@[expose] public def offset (plan : ServicePlan S) (en : Enrollment Ω) :=
  (natBits (ServiceMass.width plan en)).length + 8 * ServiceMass.width plan en

private theorem layout (env : Conditional.Environment d plan en q) (hu : d.law.support u) :
    ∃ front aux : Bits, Probe.aux d plan en u = front ++ aux ∧
      front.length = offset plan en ∧ aux.length ≤ q.endpoint := by
  let p := Probe.aux d plan en u
  let n := offset plan en
  have len : p.length = (authorityInput d.game en.book u).length + n := by
    have exactWidth := (ServiceMass.tape_uniform env.coins).1 u hu
    simp only [p,Probe.aux,octets,vectorBits,List.length_append,Probe.raw_length,exactWidth,n,offset]
  have room := env.cost.size.material u hu
  refine ⟨p.take n,p.drop n,(List.take_append_drop _ _).symm,List.length_take_of_le (by omega),?_⟩
  rw [List.length_drop]
  omega

private theorem restore (xs : Bits) :
    wire (run xs reset) 0 = false ∧ wire (run xs reset) 1 = true := by
  change (!((!((!(wire xs 0 && wire xs 0)) && wire xs 0)) &&
    (!((!(wire xs 0 && wire xs 0)) && wire xs 0)))) = false ∧
    (!((!(wire xs 0 && wire xs 0)) && wire xs 0)) = true
  cases wire xs 0 <;> decide

private theorem registers (front : Bits) (size : aux.length ≤ cap) (len : bs.length = 32)
    (i : Nat) :
    wire (run (gates (front ++ frame aux bs) (locate front.length cap)) reset)
      (Authority.Lookup.route pins 0 i) = wire (false :: true :: true :: octets bs) i := by
  let xs := gates (front ++ frame aux bs) (locate front.length cap)
  match i with
  | 0 => exact (restore xs).1
  | 1 => exact (restore xs).2
  | j+2 =>
    rw [Authority.Lookup.route,ite_eq_right (by omega),Nat.add_sub_cancel]
    by_cases small : j < 270
    · rw [pins,List.getElem?_map,List.getElem?_range small,Nat.zero_add]
      change wire (run xs reset) (1+4*j+2) = wire (true :: octets bs) j
      rw [show 1+4*j+2 = reset.length + 4*j by have : reset.length = 3 := rfl; omega,wire_after]
      exact locate_read front size len j small
    · have too : pins.length ≤ j := by rw [pins,List.length_map,List.length_range]; omega
      rw [List.getElem?_eq_none too]
      change wire (run xs reset) 0 = wire (true :: octets bs) j
      rw [(restore xs).1,wire,List.getElem?_eq_none (by rw [List.length_cons,Match.length32 _ len]; omega)]
      rfl

public theorem correct (env : Conditional.Environment d plan en q) (hu : d.law.support u)
    (len : bs.length = 32) (code : Code) :
    Reads (check (offset plan en) q.endpoint code) (Probe.aux d plan en u) bs ↔ Accept code bs := by
  obtain ⟨front,tail,eq,off,size⟩ := layout env hu
  rw [eq,← off]
  have result := rewire_run pins 0 _ _ code (registers front size len) 0
  rw [Authority.Lookup.route,ite_eq_left (by omega)] at result
  have same : frame (front ++ tail) bs = front ++ frame tail bs := by
    simp only [frame,List.append_assoc]
  change readNat (gates (frame (front ++ tail) bs) (compile front.length q.endpoint code))
    [0,0,0] % 2 = 1 ↔ _
  rw [same]
  simp only [readNat,List.foldr_cons,List.foldr_nil]
  have bit : wire (gates (front ++ frame tail bs) (compile front.length q.endpoint code)) 0 =
      wire (gates (true :: octets bs) code) 0 := by
    change wire (run (false :: true :: (front ++ frame tail bs))
      (locate front.length q.endpoint ++ reset ++ rewire pins 0 code)) 0 = _
    rw [run_append,run_append]
    exact result
  rw [bit,Accept]
  cases wire (gates (true :: octets bs) code) 0 <;> decide

end TlsAuthentication.Foundations.Generator.Suffix
