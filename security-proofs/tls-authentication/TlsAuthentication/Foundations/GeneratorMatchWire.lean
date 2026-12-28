module

public import TlsAuthentication.Foundations.GeneratorProbe
public import TlsAuthentication.Foundations.LookupProjectWire
public import TlsAuthentication.Foundations.ReplayInputBits
import all TlsAuthentication.Foundations.GeneratorProbe

/-!
# A fixed, charged test for membership in a list of generator outputs

After the single request the circuit reads 270 consecutive bits. These
include the success flag, the 13-bit length code and the 256 payload bits.
Every row begins with true, so a rejected request can never match.
-/

namespace TlsAuthentication.Foundations.Generator.Match
open Targets Circuit Spec.TlsConn Authority.Lookup

@[expose] public def positions (width : Nat) : List Nat :=
  (List.range 270).map fun i => width+i

@[expose] public def rows (targets : List Bytes) : List Row :=
  targets.map fun bs => (true :: octets bs, [1])

@[expose] public def code (width : Nat) (targets : List Bytes) : Code :=
  rewire (positions width) 0 (network 270 (rows targets) 0 1)

@[expose] public def final (width : Nat) (targets : List Bytes) : Oracle.Instruction :=
  ⟨⟨code width targets, #v[0,0,0], [], [], []⟩, ⟨[], #v[0,0,0], [], [], []⟩⟩

@[expose] public def player (k width : Nat) (targets : List Bytes) : Oracle.Player :=
  ⟨[Oracle.CopyMove.instruction k (Probe.request k)], final width targets⟩

private theorem low_bit (input : Bits) (width : Nat) (targets : List Bytes) :
    Oracle.guess (Oracle.eval (final width targets) input) ↔
      wire (gates input (code width targets)) 0 = true := by
  change readNat (gates input (code width targets)) [0,0,0] % 2 = 1 ↔ _
  simp only [readNat, List.foldr_cons, List.foldr_nil]
  cases wire (gates input (code width targets)) 0 <;> decide

private theorem selected (input answer : Bits) (width : Nat) (size : input.length = width)
    (j : Nat) (hj : j < 270) :
    wire ((positions width).map (wire (input ++ answer))) j = wire answer j := by
  unfold positions
  rw [wire, List.getElem?_map, List.getElem?_map, List.getElem?_range hj]
  change wire (input ++ answer) (width+j) = wire answer j
  rw [wire, List.getElem?_append_right (by omega), size, Nat.add_sub_cancel_left]
  rfl

private theorem accept (input answer : Bits) (width : Nat) (targets : List Bytes)
    (size : input.length = width) :
    Oracle.guess (Oracle.eval (final width targets) (input ++ answer)) ↔
      ∃ t ∈ targets, Agrees 270 answer (true :: octets t) := by
  rw [low_bit, code, rewire_wire _ _ _ _ (by omega)]
  have test := network_correct 270 (rows targets)
    ((positions width).map (wire (input ++ answer))) 0 1 0 (by decide)
  rw [Nat.mul_zero, Nat.zero_add] at test
  refine Iff.trans test ?_
  constructor
  · rintro ⟨p, hp, eq, _⟩
    obtain ⟨t, ht, rfl⟩ := List.mem_map.mp hp
    exact ⟨t, ht, fun j hj => (selected input answer width size j hj).symm.trans (eq j hj)⟩
  · rintro ⟨t, ht, eq⟩
    refine ⟨(true :: octets t, [1]), List.mem_map.mpr ⟨t, ht, rfl⟩, ?_, ?_⟩
    · exact fun j hj => (selected input answer width size j hj).trans (eq j hj)
    · exact (by decide +kernel : outputBit 0 [1] = true)

public theorem guess {X : Type} {input : Bits} {k width : Nat} {targets : List Bytes}
    {step : X → Oracle.Move → X × Bits} {s : X} (size : input.length = width) :
    Oracle.guess (Oracle.run (player k width targets) input step s).2 ↔
      ∃ t ∈ targets, Agrees 270 (step s (Probe.request k)).2 (true :: octets t) := by
  change Oracle.guess (Oracle.eval (final width targets)
    (input ++ (step s (Oracle.eval (Oracle.CopyMove.instruction k (Probe.request k)) input)).2)) ↔ _
  rw [Oracle.CopyMove.eval k (Probe.request k) (by decide : 0 < 8) (Nat.lt_two_pow_self (n := k))]
  exact accept input _ _ _ size

private theorem length32 (bs : Bytes) (n : bs.length = 32) : (octets bs).length = 269 := by
  rw [octets, vectorBits, List.length_append, Probe.raw_length, n]
  rfl

public theorem agrees_eq {bs t : Bytes} (len : bs.length = 32) (target : t.length = 32)
    (h : Agrees 270 (true :: octets bs) (true :: octets t)) : bs = t := by
  have same : ReplayInput.Same (octets bs) (octets t) := by
    intro i
    by_cases hi : i < 269
    · exact h (i+1) (by omega)
    · rw [wire, wire,
          List.getElem?_eq_none (by rw [length32 bs len]; omega),
          List.getElem?_eq_none (by rw [length32 t target]; omega)]
  exact (ReplayInput.octetList (x := bs) (y := t) (a := []) (b := [])
    (by simpa only [List.append_nil] using same)).1

end TlsAuthentication.Foundations.Generator.Match
