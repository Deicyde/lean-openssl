module

public import TlsAuthentication.Foundations.LookupGates

/-!
# Public input and literal pins for a service circuit

The CA input starts with the public encoding. A fixed width selects just
that prefix, regardless of the remaining tape. Earlier gates shift both
the prefix and the two constant wires by their number of outputs.
-/

namespace TlsAuthentication.Foundations.Authority.Machine
open Targets Circuit

@[expose] public def publicPins (offset w : Nat) : List Nat :=
  (List.range w).map (fun i => offset + (i+2))

@[expose] public def literalPins (offset : Nat) (data : Bits) : List Nat :=
  data.map (fun b => offset + (if b then 1 else 0))

public theorem public_pins_length (offset w : Nat) : (publicPins offset w).length = w := by
  rw [publicPins,List.length_map,List.length_range]

public theorem literal_pins_length (offset : Nat) (data : Bits) :
    (literalPins offset data).length = data.length := by
  rw [literalPins,List.length_map]

public theorem public_pins_bounded (offset w : Nat) :
    ∀ i ∈ publicPins offset w, i ≤ offset+w+1 := by
  intro i mem
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp mem
  have := List.mem_range.mp hj
  omega

public theorem literal_pins_bounded (offset : Nat) (data : Bits) :
    ∀ i ∈ literalPins offset data, i ≤ offset+1 := by
  intro i mem
  obtain ⟨b,_,rfl⟩ := List.mem_map.mp mem
  split <;> omega

private theorem wire_shift (input : Bits) (code : Lookup.Code) (i : Nat) :
    wire (gates input code) (code.length+i) = wire (false :: true :: input) i :=
  Lookup.wire_after _ _ _

public theorem public_bits (pub rest : Bits) (code : Lookup.Code) :
    (publicPins code.length pub.length).map (wire (gates (pub ++ rest) code)) = pub := by
  apply List.ext_getElem (by rw [List.length_map,public_pins_length])
  intro i hi hi'
  simp only [publicPins,List.getElem_map,List.getElem_range,wire_shift]
  change wire (pub ++ rest) i = pub[i]
  rw [wire,List.getElem?_append_left hi',List.getElem?_eq_getElem hi']
  rfl

public theorem public_pins (p : PublicInput) (rest : Bits) (code : Lookup.Code) :
    (publicPins code.length (initialBits p).length).map
      (wire (gates (initialBits p ++ rest) code)) = initialBits p :=
  public_bits _ _ _

public theorem literal_pins (data input : Bits) (code : Lookup.Code) :
    (literalPins code.length data).map (wire (gates input code)) = data := by
  apply List.ext_getElem (by rw [List.length_map,literal_pins_length])
  intro i hi hi'
  simp only [literalPins,List.getElem_map,wire_shift]
  cases data[i] <;> rfl

end TlsAuthentication.Foundations.Authority.Machine
