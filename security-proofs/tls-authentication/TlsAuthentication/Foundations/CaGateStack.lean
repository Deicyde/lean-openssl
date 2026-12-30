module

public import TlsAuthentication.Foundations.CaGateCode
import all TlsAuthentication.Foundations.CaExactWires
import all TlsAuthentication.Foundations.Resources

/-!
# Appending an endpoint to an existing NAND program

The original false register remains accessible after every prefix. Two
NANDs recreate the constant registers at the top of the stack, so the
endpoint may read any of the caller's registers through its list of pins.
-/

namespace TlsAuthentication.Foundations.Authority.Machine
open Targets Circuit Lookup Exact

variable (earlier : List (Nat × Nat)) (c : Cost.Code) (pins : List Nat) (input : Bits)

@[expose] public def stack : Cost.Code :=
  let next := relocated c (pins.map (· + 2))
  { next with gates := earlier ++ [(earlier.length,earlier.length),(0,0)] ++ next.gates }

public theorem stack_length :
    (stack earlier c pins).gates.length = earlier.length + 2 + c.gates.length := by
  simp only [stack,List.length_append,relocated_length,List.length_cons,List.length_nil]

private theorem constants :
    gates input (earlier ++ [(earlier.length,earlier.length),(0,0)]) =
      false :: true :: gates input earlier := by
  have zero : wire (gates input earlier) earlier.length = false :=
    wire_after (false :: true :: input) earlier 0
  change run (false :: true :: input) (earlier ++ _) = _
  rw [run_append]
  have step (xs : Bits) (j : Nat) :
      run xs [(j,j),(0,0)] =
        (!(!(wire xs j && wire xs j) && !(wire xs j && wire xs j))) ::
          (!(wire xs j && wire xs j)) :: xs := rfl
  change run (gates input earlier) [(earlier.length,earlier.length),(0,0)] = _
  rw [step,zero]
  rfl

public theorem stack_gates :
    gates input (stack earlier c pins).gates =
      gates (gates input earlier) (relocated c (pins.map (· + 2))).gates := by
  change run (false :: true :: input) ((earlier ++ [(earlier.length,earlier.length),(0,0)]) ++
    (relocated c (pins.map (· + 2))).gates) = _
  rw [run_append]
  exact congrArg (fun bits => run bits (relocated c (pins.map (· + 2))).gates)
    (constants earlier input)

private theorem stack_input :
    (pins.map (· + 2)).map (wire (gates (gates input earlier) [])) =
      pins.map (wire (gates input earlier)) := by
  rw [List.map_map]
  rfl

public theorem stack_eval :
    (stack earlier c pins).eval input = c.eval (pins.map (wire (gates input earlier))) := by
  rw [← stack_input earlier pins input,← relocated_eval]
  unfold Cost.Code.eval
  rw [stack_gates]
  rfl

public theorem stack_wire (i : Nat) :
    wire (gates input (stack earlier c pins).gates)
      (atGate (pins.map (· + 2)) c.gates.length i) =
        wire (gates (pins.map (wire (gates input earlier))) c.gates) i := by
  rw [stack_gates,relocated_wire,stack_input]

public theorem stack_read (idx : List Nat) :
    readNat (gates input (stack earlier c pins).gates)
      (idx.map (atGate (pins.map (· + 2)) c.gates.length)) =
        readNat (gates (pins.map (wire (gates input earlier))) c.gates) idx :=
  Exact.read_eq _ _ _ (stack_wire earlier c pins input) idx

public theorem stack_preserve (i : Nat) :
    wire (gates input (stack earlier c pins).gates) (c.gates.length + 2 + i) =
      wire (gates input earlier) i := by
  rw [stack_gates,show c.gates.length + 2 + i =
    (relocated c (pins.map (· + 2))).gates.length + (i+2) by rw [relocated_length]; omega]
  exact wire_after (false :: true :: gates input earlier)
    (relocated c (pins.map (· + 2))).gates (i+2)

public theorem stack_preserve_map (idx : List Nat) :
    (idx.map (c.gates.length + 2 + ·)).map (wire (gates input (stack earlier c pins).gates)) =
      idx.map (wire (gates input earlier)) := by
  rw [List.map_map]
  exact List.map_congr_left fun i _ => stack_preserve earlier c pins input i

public theorem stack_preserve_read (idx : List Nat) :
    readNat (gates input (stack earlier c pins).gates) (idx.map (c.gates.length + 2 + ·)) =
      readNat (gates input earlier) idx :=
  Exact.read_eq _ _ _ (stack_preserve earlier c pins input) idx

end TlsAuthentication.Foundations.Authority.Machine
