module

public import TlsAuthentication.Foundations.SignBitsFields
import all TlsAuthentication.Foundations.SignBitsFields
import all TlsAuthentication.Foundations.SignBitsLogic

/-!
# Appending answer gates to a fixed authority circuit

The shared computation stays literally at the start of the program.
This allows its original encoded price to be used separately from the
new gates and the final packet's wire addresses.
-/

namespace TlsAuthentication.Foundations.Authority.Machine
open Targets Circuit Signatures.Order Signatures.Order.BitsTest Authority.Lookup

variable {A : Type} {input : A → Bits} {ans : A → Bytes} {n width : Nat}

/-- Expose just the new gates needed for the requested output columns. -/
public theorem compute_suffix (base : Code) {cols : List (Bit A)}
    (easy : Simple (fun u => gates (input u) base) cols n) :
    ∃ rest : Code, rest.length ≤ gatesFor n * cols.length ∧
      Visible (fun u => gates (input u) (base ++ rest)) cols := by
  have seen : Includes (fun u => gates (input u) base) (fun u => gates (input u) base) := by
    rintro (_|_|i)
    · exact ⟨base.length+0,fun u => wire_after (false :: true :: input u) base 0⟩
    · exact ⟨base.length+1,fun u => wire_after (false :: true :: input u) base 1⟩
    · exact ⟨i,fun _ => rfl⟩
  obtain ⟨rest,len,out⟩ := BitsTest.build seen cols easy
  refine ⟨rest,len,?_⟩
  have eq (u : A) : gates (input u) (base ++ rest) =
      Authority.Lookup.run (gates (input u) base) rest := run_append _ _ _
  simp only [eq]
  exact out

/-- One answer round with the given base program, a bounded suffix and
an explicit bound on the remaining description fields. -/
public theorem answer_suffix (base : Code) (max : width ≤ 65535)
    (size : ∀ u, (ans u).length ≤ width)
    (easy : Simple (fun u => gates (input u) base) (bytes width ans) n) :
    ∃ (rest : Code) (r : Round), r.code = base ++ rest ∧
      rest.length ≤ gatesFor n * (16 + 8 * width) ∧ fields r ≤ tailCount width ∧
      ∀ u, (Oracle.eval ⟨r,Online.blank⟩ (input u)).left = ans u := by
  obtain ⟨rest,len,seen⟩ := compute_suffix (input := input) base easy
  rw [bytes_length] at len
  let moves : A → Oracle.Move := fun u => ⟨0,0,[],ans u⟩
  obtain ⟨r,eq,paid,correct⟩ := tail_round (m := moves) (w := width)
    (input := input) seen size max
  exact ⟨rest,r,eq,len,paid,correct⟩

end TlsAuthentication.Foundations.Authority.Machine
