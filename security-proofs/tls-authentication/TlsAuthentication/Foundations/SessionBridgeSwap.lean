module

public import TlsAuthentication.Foundations.SessionProduct
import all TlsAuthentication.Foundations.Channel
import all TlsAuthentication.Foundations.Oracle

/-!
# Reusing the ideal privacy run as a record integrity run

The original seal oracle uses the right payload on the ideal privacy side
and the left payload for integrity. Swap the two circuits of each query,
leaving the final instruction intact. The resulting player has the same
charged length. Its run is identical on all histories on which the
privacy packet pairs have equal lengths and headers.
-/

namespace TlsAuthentication.Foundations.Origins.SessionBridge
open Targets Composition Oracle Channel Spec.Tls13

variable {Ω : Type} {d : Law Ω} {l : Limits} {n : Nat}

@[expose] public def flipQuery (u : Instruction) : Instruction := ⟨u.second, u.first⟩

@[expose] public def integrity (p : Player) : Player :=
  ⟨p.queries.map flipQuery, p.final⟩

public theorem same_work (p : Player) :
    ((integrity p).queries.map Instruction.size).sum =
      (p.queries.map Instruction.size).sum := by
  apply congrArg List.sum
  rw [integrity, List.map_map]
  apply List.map_inj_left.mpr
  intro u _
  exact Nat.add_comm _ _

public theorem integrity_eligible {p : Player} (ok : Eligible l p) :
    Eligible l (integrity p) := by
  refine ⟨?_, ?_⟩
  · simpa only [integrity, List.length_map] using ok.1
  · rw [same_work]
    exact ok.2

/-- A public deterministic transformation preserves the challenge law.
The new player's whole description is independent of its challenge. -/
@[expose] public def integrityChallenge (c : Challenge d l n) : Challenge d l n :=
  let split : SessionProduct.Split d c.player c.tape n := ⟨c.uniform, c.independent⟩
  split.challenge (fun player => ⟨integrity player.val, integrity_eligible player.property⟩)

@[expose] public def Compatible (m : Move) : Prop :=
  m.left.length = m.right.length ∧ m.left.take 5 = m.right.take 5

/-- Packet pairing is needed only on the actual adaptive query path. -/
@[expose] public def Paired (s : Suite) (key iv : Bytes) :
    List Instruction → Seals → Circuit.Bits → Prop
  | [], _, _ => True
  | u :: us, st, past =>
    let m := eval u past
    let result := sealStep s key iv (some true) st m
    Compatible m ∧ Paired s key iv us result.1 (past ++ result.2)

@[expose] public def WellPaired (s : Suite) (p : Player) (coins : Bytes) : Prop :=
  Paired s (coins.take s.keyLen) (coins.drop s.keyLen) p.queries {} []

private theorem step (s : Suite) (key iv : Bytes) (state : Seals)
    (u : Instruction) (past : Circuit.Bits) (good : Compatible (eval u past)) :
    sealStep s key iv none state (eval (flipQuery u) past) =
    sealStep s key iv (some true) state (eval u past) := by
  have left : (eval (flipQuery u) past).left = (eval u past).right := rfl
  simp only [sealStep, Option.isNone_none, Option.isNone_some, Bool.true_or, Bool.false_or,
    good.1, good.2, beq_self_eq_true, Bool.and_self, left, reduceCtorEq, ↓reduceIte]

private def fold (s : Suite) (key iv : Bytes) (side : Option Bool)
    (st : Seals) (past : Circuit.Bits) (us : List Instruction) :=
  us.foldl (fun (state, bits) u =>
    let (next, reply) := sealStep s key iv side state (eval u bits)
    (next, bits ++ reply)) (st, past)

private theorem queries (s : Suite) (key iv : Bytes) (us : List Instruction)
    (st : Seals) (past : Circuit.Bits) (good : Paired s key iv us st past) :
    fold s key iv none st past (us.map flipQuery) = fold s key iv (some true) st past us := by
  induction us generalizing st past with
  | nil => rfl
  | cons u us ih =>
    rw [Paired] at good
    simp only [fold, List.map_cons, List.foldl_cons, step s key iv st u past good.1]
    exact ih _ _ good.2

/-- All responses, the final ledger, and the final output move agree.
The packet algorithms and their failure paths are the original ones. -/
public theorem run_eq {s : Suite} {p : Player} {coins : Bytes} (good : WellPaired s p coins) :
    run (integrity p) [] (sealStep s (coins.take s.keyLen) (coins.drop s.keyLen) none) {} =
    run p [] (sealStep s (coins.take s.keyLen) (coins.drop s.keyLen) (some true)) {} := by
  have eq := queries s (coins.take s.keyLen) (coins.drop s.keyLen) p.queries {} [] good
  exact congrArg (fun result : Seals × Circuit.Bits => (result.1, eval p.final result.2)) eq

end TlsAuthentication.Foundations.Origins.SessionBridge
