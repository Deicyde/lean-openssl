module

public import TlsAuthentication.Foundations.Oracle
public import TlsAuthentication.Foundations.PKI
public import TlsAuthentication.Foundations.Service
import all HostComp
import all Partial

/-! # Deployment inputs, key generation, independent samples and client DRBG game -/

namespace TlsAuthentication.Foundations
open Targets Composition Spec.TlsConn

/-- A deployment supplies no client code and no adversary interpreter. Both are
fixed by the target. Service code, joint sampling and public inputs are explicit. -/
public structure Deployment (Ω S : Type) where
  address : Vector UInt8 4
  limits : Limits
  law : Law Ω
  publicInput : Ω → PublicInput
  host : Ω → Spec.Host
  initial : Ω → S
  server : Server S

variable {Ω S : Type}

public abbrev Deployment.Attacker (d : Deployment Ω S) :=
  {c : Circuit.Program // Circuit.Eligible d.limits c}

@[expose] public def Deployment.game (d : Deployment Ω S) : Game Ω S d.Attacker where
  address := d.address
  limits := d.limits
  law := d.law
  publicInput := d.publicInput
  host := d.host
  initial := d.initial
  server := d.server
  interpret := fun _ a p => Circuit.run p a.val (Circuit.initialBits p)

/-- The issuer and service credential sampler is external. Its actual output
distribution is challenged by the two independent signature games. A seed can
encode every predeployment choice, including unsuccessful keygen/retry attempts. -/
public structure Enrollment (Ω : Type) where
  width : Nat
  seed : Ω → Bytes
  generate : Bytes → PublicInput × Authority × (Key → Option Bytes)
  signWidth : Nat

@[expose] public def Enrollment.book (en : Enrollment Ω) (ω : Ω) : Authority :=
  (en.generate (en.seed ω)).2.1

/-- All published handles identify the intended private credential. Separate
handles for one key return the same value. The challenger must be able to expose
every private credential. Multiple names may share a key. The SNI and transcript must disambiguate them. -/
public structure Registered (d : Deployment Ω S) (en : Enrollment Ω) : Prop where
  sampled : ∀ ω, d.law.support ω →
    let keys := d.server.credential (d.initial ω)
    en.generate (en.seed ω) = (d.publicInput ω, en.book ω, keys)
  handles : d.game.Published
  ownership : ∀ ω, d.law.support ω → ∀ grant ∈ (d.publicInput ω).directory,
    ∃ sk, d.server.credential (d.initial ω) grant.key = some sk ∧
      d.server.publicKey sk = some grant.key

/-- The server tape consists of a fresh random, hybrid-capable KEX coins and a
signing tape for each slot. No shared bytes between any two fields or slots. -/
@[expose] public def serviceTape (d : Deployment Ω S) (plan : ServicePlan S) (ω : Ω) : Bytes :=
  (List.range plan.slots).flatMap fun i =>
    d.server.ephemeral (d.initial ω) i ++ plan.signCoins (d.initial ω) i

public structure IndependentCoins (d : Deployment Ω S) (plan : ServicePlan S)
    (en : Enrollment Ω) : Prop where
  lengths : ∀ ω, d.law.support ω → ∀ i, i < plan.slots →
    (d.server.ephemeral (d.initial ω) i).length = 96 ∧
    (plan.signCoins (d.initial ω) i).length = en.signWidth
  seedLength : ∀ ω, d.law.support ω → (en.seed ω).length = en.width
  joint : Oracle.Uniform d.law (fun ω => en.seed ω ++ serviceTape d plan ω)
    (en.width + plan.slots * (96 + en.signWidth))
  host : ∀ (tape : Fin (d.limits.rounds + 1) → Fin d.limits.bytesPerPart → UInt8)
      (E : Bytes → S → Prop),
    d.law.probability (fun ω => E (en.seed ω) (d.initial ω) ∧
      ∀ i j, d.host ω i.val .randomByte j.val = tape i j) *
        (256 : Rat) ^ ((d.limits.rounds + 1) * d.limits.bytesPerPart) =
    d.law.probability (fun ω => E (en.seed ω) (d.initial ω))

namespace Generator

public structure State where
  rng : Rng
  part : Nat := 0
  used : Nat := 0
  ideal : Bytes
  stopped : Bool := false

/-- The tag selects public/private DRBG. The index is the calling host part.
Each request pays one packet byte per output byte. Repeated requests in a part
continue its byte counter. Moving backwards, exhausting the host grid, or a failed
draw permanently stops this oracle. Setup has its own host part zero. -/
@[expose] public def query (d : Deployment Ω S) (ω : Ω) (replace : Bool) (st : State)
    (q : Oracle.Move) : State × Circuit.Bits := Id.run do
  let stop := ({st with stopped := true}, [false])
  if st.stopped || q.index == 0 || q.index < st.part || q.index > d.limits.rounds then return stop
  let offset := if q.index = st.part then st.used else 0
  let env := Env.mk d.address (d.publicInput ω).epoch
  let source := if q.tag % 2 = 0 then RandomSource.publicDrbg else RandomSource.privateDrbg
  let n := q.left.length
  let (out, counts) := (st.rng.draw env source n).run.runFrom (d.host ω q.index)
    (fun op => if op = .randomByte then offset else 0)
  let some (bs, rng) := out | return stop
  if counts .randomByte > d.limits.bytesPerPart || n > st.ideal.length then return stop
  let answer := if replace then st.ideal.take n else bs
  return (⟨rng, q.index, counts .randomByte, st.ideal.drop n, false⟩, true :: Circuit.octets answer)

/-- Give the distinguisher the auxiliary inputs needed to simulate the service.
The host byte grid remains independent of all these values. -/
@[expose] public def Test (d : Deployment Ω S) (plan : ServicePlan S) (en : Enrollment Ω)
    (ω : Ω) (p : Oracle.Player)
    (replace : Bool) (ideal : Bytes) : Prop :=
  let pub := d.publicInput ω
  let env := Env.mk d.address pub.epoch
  match (Rng.setup env pub.cfg).run.run (d.host ω 0) with
  | .loops => False
  | .done rng =>
    let aux := authorityInput d.game en.book ω ++ Circuit.octets (serviceTape d plan ω)
    Oracle.guess (Oracle.run p aux (query d ω replace)
      { rng, ideal }).2

/-- A finite independent extension with the exact original marginal. -/
@[expose] public def Product {Ξ : Type} (base : Law Ω) (joint : Law Ξ)
    (project : Ξ → Ω) (coins : Ξ → Bytes) (n : Nat) : Prop :=
  Oracle.Uniform joint coins n ∧
    (∀ E : Ω → Prop, joint.probability (fun ξ => E (project ξ)) = base.probability E) ∧
    ∀ (E : Ω → Prop) (bs : Bytes), bs.length = n →
      joint.probability (fun ξ => E (project ξ) ∧ coins ξ = bs) * (256 : Rat)^n =
        base.probability E

end Generator

/-- Adaptive pseudorandomness after real setup, for both DRBGs together. The
comparison preserves request sizes, host part boundaries and public failure bits. -/
@[expose] public def GeneratorSecurity (d : Deployment Ω S) (plan : ServicePlan S)
    (en : Enrollment Ω) (l : Limits) (epsilon : Rat) : Prop :=
  ∀ {Ξ : Type} (joint : Law Ξ) (project : Ξ → Ω) (tape : Ξ → Bytes),
    Generator.Product d.law joint project tape l.bytesPerPart →
    ∀ p, Oracle.Eligible l p →
      Oracle.Gap
        (joint.probability (fun ξ => Generator.Test d plan en (project ξ) p false (tape ξ)))
        (joint.probability (fun ξ => Generator.Test d plan en (project ξ) p true (tape ξ))) epsilon

end TlsAuthentication.Foundations
