module

public import TlsAuthentication.Targets

/-!
# Finite, adaptive oracle experiments for the assumptions

A player is fixed before the coins are sampled. Both output circuits in a move
see the same public bit string. Only oracle replies extend that string. All gates,
addresses, packet bits and the terminal output count towards the description bound.
-/

namespace TlsAuthentication.Foundations.Oracle
open Targets Composition

public structure Move where
  tag : Nat
  index : Nat
  left : Bytes
  right : Bytes

public structure Instruction where
  first : Circuit.Round
  second : Circuit.Round

public structure Player where
  queries : List Instruction
  final : Instruction

@[expose] public def Instruction.size (u : Instruction) : Nat := u.first.size + u.second.size

@[expose] public def Eligible (l : Limits) (p : Player) : Prop :=
  p.queries.length ≤ l.rounds ∧ (p.queries.map Instruction.size).sum + p.final.size ≤ l.work

@[expose] public def payload (bits : Circuit.Bits) (q : Circuit.Round) : Bytes :=
  (q.packet.take (Circuit.readNat bits q.count)).map
    (fun byte => UInt8.ofNat (Circuit.readNat bits byte.toList))

@[expose] public def eval (u : Instruction) (past : Circuit.Bits) : Move :=
  let f := Circuit.gates past u.first.code
  let s := Circuit.gates past u.second.code
  ⟨Circuit.readNat f u.first.tag.toList, Circuit.readNat f u.first.argument,
    payload f u.first, payload s u.second⟩

@[expose] public def run {X : Type} (p : Player) (start : Circuit.Bits)
    (step : X → Move → X × Circuit.Bits) (s : X) : X × Move :=
  let (state, past) := p.queries.foldl (fun (x, bits) u =>
    let (next, reply) := step x (eval u bits)
    (next, bits ++ reply)) (s, start)
  (state, eval p.final past)

@[expose] public def guess (m : Move) : Prop := m.tag % 2 = 1

/-- Two-sided distinguishing advantage, without division by a success probability. -/
@[expose] public def Gap (x y e : Rat) : Prop := x ≤ y + e ∧ y ≤ x + e

/-- Exact uniformity of a complete fixed-length byte string. Splitting the string
into disjoint blocks gives the independent coins of a primitive experiment. -/
@[expose] public def Uniform {Ω : Type} (law : Law Ω) (tape : Ω → Bytes) (width : Nat) : Prop :=
  (∀ ω, law.support ω → (tape ω).length = width) ∧
    ∀ bs : Bytes, bs.length = width →
      law.probability (fun ω => tape ω = bs) * (256 : Rat) ^ width = 1

end TlsAuthentication.Foundations.Oracle
