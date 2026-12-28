module

public import TlsAuthentication.Foundations.ReplaySetup
public import TlsAuthentication.Foundations.SeenHost
import all TlsAuthentication.Targets.Environment
import all Spec
import all tls.Connection
import all HostComp
import all Partial

/-! # A bounded initialization on two host tapes

First replace the byte stream while retaining the entire clock stream,
using only the budget consumed on the original run. Then replace the clock
by one with the same initial second. No budget is required of the copy.
-/

namespace TlsAuthentication.Foundations.ReplayHost
open Targets Composition Experiment Spec.TlsConn

public theorem start_congr {addr : Vector UInt8 4} {cfg : Config} {a b : Spec.Host}
    {l : Limits} {plan : Plan Call Result World} {start : State}
    (budget : usesBudget (spec addr) ⟨cfg, a, plan⟩ l)
    (done : (setup addr cfg).run.run (a 0) = .done start)
    (bytes : ∀ i, i < l.bytesPerPart → a 0 .randomByte i = b 0 .randomByte i)
    (time : a 0 .clock 0 / 10^9 = b 0 .clock 0 / 10^9) :
    (setup addr cfg).run.run (b 0) = .done start ∧
      stepBudget (spec addr) a l plan 0 start := by
  let n : Spec.HostOp → Nat := fun _ => 0
  let m := ((setup addr cfg).run.runFrom (a 0) n).2
  have hit : (setup addr cfg).run.runFrom (a 0) n = (.done start, m) :=
    Prod.ext done rfl
  unfold usesBudget at budget
  dsimp only [spec] at budget
  rw [hit] at budget
  have bound : m .randomByte ≤ l.bytesPerPart := budget.1
  refine ⟨?_, budget.2⟩
  let mixed : Spec.Answers := fun
    | .clock => a 0 .clock
    | .randomByte => b 0 .randomByte
  have copy : (setup addr cfg).run.runFrom mixed n = (.done start, m) := by
    apply congr_run hit
    intro op i _ hi
    cases op with
    | clock => rfl
    | randomByte => exact bytes i (Nat.lt_of_lt_of_le hi bound)
  rw [← setup_clock addr cfg mixed (b 0) (fun _ => rfl) time]
  exact congrArg Prod.fst copy

end TlsAuthentication.Foundations.ReplayHost
