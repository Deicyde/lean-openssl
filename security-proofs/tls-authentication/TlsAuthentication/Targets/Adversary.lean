module

public import TlsAuthentication.Targets.Game

/-!
# A fixed class of adaptive adversaries

One finite nonuniform Boolean circuit per round. Each circuit sees only public
initial data and the ordered replies to the preceding rounds. Program size charges
gate addresses, literal advice, output wires and packet capacity. This is a circuit
description budget, with oracle I/O separate from the cost of the honest endpoints.
-/

namespace TlsAuthentication.Targets
open Spec.TlsConn Experiment

namespace Circuit

public abbrev Bits := List Bool

/-- Little-endian bits, with a unary length prefix for variable-length integers. -/
@[expose] public def natBits (n : Nat) : Bits :=
  let width := n.log2 + 1
  List.replicate width true ++ [false] ++ (List.range width).map n.testBit

@[expose] public def intBits (n : Int) : Bits := decide (n < 0) :: natBits n.natAbs

@[expose] public def vectorBits {α : Type} (f : α → Bits) (xs : List α) : Bits :=
  natBits xs.length ++ xs.flatMap f

@[expose] public def octets (xs : Bytes) : Bits :=
  vectorBits (fun b => (List.range 8).map b.toNat.testBit) xs

/-- The key at each published index is checked separately by Published. -/
@[expose] public def initialBits (p : PublicInput) : Bits :=
  octets p.cfg.host ++ vectorBits (fun x => natBits x.toNat) p.cfg.groups ++
  vectorBits (fun x => natBits x.toNat) p.cfg.keyShareGroups ++
  vectorBits (fun x => natBits x.toNat) p.cfg.signatureAlgorithms ++
  vectorBits octets p.cfg.anchors ++ natBits p.epoch ++ vectorBits octets p.publicCertificates ++
  vectorBits (fun d => octets d.name ++ natBits d.certificateIndex ++
    natBits d.start ++ natBits d.stop) p.directory

@[expose] public def clientReply : Result → Bits
  | .ret i => [false, false] ++ intBits i
  | .retBytes i bs => [false, true] ++ intBits i ++ octets bs
  | .retCount i n => [true, false] ++ intBits i ++ natBits n

/-- Gates address the two constants, the public tape and previously computed
bits. Each new result is prepended. Any out-of-range read gives zero. -/
@[expose] public def wire (bits : Bits) (i : Nat) : Bool := bits[i]?.getD false

@[expose] public def gates (input : Bits) (code : List (Nat × Nat)) : Bits :=
  code.foldl (fun bits gate =>
    (!(wire bits gate.1 && wire bits gate.2)) :: bits) (false :: true :: input)

@[expose] public def readNat (bits : Bits) (indices : List Nat) : Nat :=
  indices.foldr (fun i n => 2 * n + if wire bits i then 1 else 0) 0

/-- Every output bit is a wire address. The packet may have a variable used length. -/
public structure Round where
  code : List (Nat × Nat)
  tag : Vector Nat 3
  argument : List Nat
  count : List Nat
  packet : List (Vector Nat 8)

public abbrev Program := List Round

@[expose] public def indicesSize (xs : List Nat) : Nat :=
  (natBits xs.length).length + (xs.map (fun i => (natBits i).length)).sum

@[expose] public def Round.size (q : Round) : Nat :=
  indicesSize (q.code.flatMap fun pair => [pair.1, pair.2]) +
    indicesSize q.tag.toList + indicesSize q.argument + indicesSize q.count +
    indicesSize (q.packet.flatMap Vector.toList)

@[expose] public def size (program : Program) : Nat := (program.map Round.size).sum

/-- Tags 0 and 7 halt. Other tags choose connect, feed, drain, getError,
a server query, or disclosure by directory index. An invalid index halts.
Each step receives exactly its public answer, with a self-delimiting encoding. -/
@[expose] public def run (p : PublicInput) : Program → Bits → Script
  | [], _ => .stop
  | q :: qs, past =>
    let bits := gates past q.code
    let n := readNat bits q.argument
    let packet := (q.packet.take (readNat bits q.count)).map
      (fun byte => UInt8.ofNat (readNat bits byte.toList))
    let client := fun cmd => Script.client cmd fun r => run p qs (past ++ clientReply r)
    let next := fun bs => run p qs (past ++ octets bs)
    match readNat bits q.tag.toList with
    | 1 => client .connect
    | 2 => client (.feed packet)
    | 3 => client (.drain n)
    | 4 => client (.getError (if n % 2 = 0 then Int.ofNat (n / 2) else Int.negSucc (n / 2)))
    | 5 => .server n packet next
    | 6 => match p.directory[n]? with
      | some d => .corrupt d.key next
      | none => .stop
    | _ => .stop

@[expose] public def Eligible (l : Limits) (program : Program) : Prop :=
  program.length ≤ l.rounds ∧ size program ≤ l.work

end Circuit

namespace Game
variable {Ω S A : Type} (g : Game Ω S A)

/-- The public encoding identifies every grant's key. All live credentials have
a disclosure handle, including credentials for other services. The published
certificate is a key encoding only. It does not itself grant authority. -/
@[expose] public def Published : Prop :=
  ∀ ω, g.law.support ω →
    let p := g.publicInput ω
    (∀ d ∈ p.directory, ∃ der cert, p.publicCertificates[d.certificateIndex]? = some der ∧
      Spec.X509.decode der = some cert ∧
      Spec.Keys.publicKey cert.tbsCertificate.subjectPublicKeyInfo = some d.key) ∧
    (∀ k secret, g.server.credential (g.initial ω) k = some secret →
      ∃ d ∈ p.directory, d.key = k)

/-- Both inclusions use one choice of program for all tapes. This rules out
selecting a different adversary after observing the private randomness. -/
@[expose] public def AdversaryClass : Prop :=
  let represents := fun (a : A) (c : Circuit.Program) =>
    ∀ ω, g.law.support ω →
      g.script a ω = Circuit.run (g.publicInput ω) c (Circuit.initialBits (g.publicInput ω))
  (∀ c, Circuit.Eligible g.limits c → ∃ a, represents a c) ∧
  (∀ a, ∃ c, Circuit.Eligible g.limits c ∧ represents a c)

end Game
end TlsAuthentication.Targets
