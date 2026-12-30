module

public import TlsAuthentication.Foundations.CaExecInputRows
import all TlsAuthentication.Foundations.CaPathCut
import all TlsAuthentication.Foundations.PKI
import all TlsAuthentication.Targets.Adversary
import all TlsAuthentication.Targets.Game

/-!
# The exact service inputs carried by the CA game

Recover public TLS initialization, skip the public issuance ledger and
index the credential vector by the decoded directory keys. Repeated
grants for a key carry the same value. Publication also excludes any
credential for a key omitted from the directory.
-/

namespace TlsAuthentication.Foundations.Authority.Machine
open Targets Circuit Signatures.Order.ServiceRun

public def byKey : List Grant → List (Option Bytes) → Key → Option Bytes
  | g :: gs, data :: rest, key => if g.key = key then data else byKey gs rest key
  | _, _, _ => none

private theorem at_key (dir : List Grant) (cred : Key → Option Bytes) (key : Key)
    (covered : ∀ sk, cred key = some sk → ∃ g ∈ dir, g.key = key) :
    byKey dir (dir.map (fun g => cred g.key)) key = cred key := by
  induction dir with
  | nil =>
    cases h : cred key with
    | none => rfl
    | some sk =>
      obtain ⟨_,mem,_⟩ := covered sk h
      contradiction
  | cons g gs ih =>
    rw [List.map_cons,byKey]
    split
    · rename_i same
      rw [same]
    rename_i different
    apply ih
    intro sk hit
    obtain ⟨entry,mem,eq⟩ := covered sk hit
    rcases List.mem_cons.mp mem with rfl | tail
    · contradiction
    exact ⟨entry,tail,eq⟩

public theorem by_key (dir : List Grant) (cred : Key → Option Bytes)
    (covered : ∀ key sk, cred key = some sk → ∃ g ∈ dir, g.key = key) :
    byKey dir (dir.map (fun g => cred g.key)) = cred :=
  funext fun key => at_key dir cred key (covered key)

@[expose] public def readInputWithTail (bits : Bits) :
    Option ((PublicInput × (Key → Option Bytes)) × Bits) := do
  let (p,rest) ← readPublicWithTail bits
  let data ← skipBook rest
  let (credentials,tail) ← readVector readCredential data
  if credentials.length = p.directory.length then
    return ((p,byKey p.directory credentials),tail)
  else none

@[expose] public def readInput (bits : Bits) : Option (PublicInput × (Key → Option Bytes)) :=
  (readInputWithTail bits).map Prod.fst

variable {Ω S A : Type} {g : Game Ω S A} {d : Deployment Ω S} {plan : ServicePlan S}
  {en : Enrollment Ω} {q : Resources} {ω : Ω}

public theorem read_input_tail (pub : g.Published) (hw : g.law.support ω)
    (book : Ω → Authority) (tail : Bits) :
    readInputWithTail (authorityInput g book ω ++ tail) =
      some ((g.publicInput ω,g.server.credential (g.initial ω)),tail) := by
  let cred := g.server.credential (g.initial ω)
  let dir := (g.publicInput ω).directory
  change readInputWithTail (initialBits (g.publicInput ω) ++ (book ω).publicBits ++
    vectorBits (fun h => credentialField (cred h.key)) dir ++ tail) = _
  rw [List.append_assoc,List.append_assoc,readInputWithTail,read_public_tail (pub ω hw).1]
  simp only [Bind.bind,Option.bind,skip_book,read_credentials,List.length_map,dir,
    ↓reduceIte,Pure.pure]
  rw [by_key _ _ (pub ω hw).2]

public theorem read_input_exact (env : Conditional.Environment d plan en q)
    (hw : d.law.support ω) :
    readInput (authorityInput d.game en.book ω) =
      some (d.publicInput ω,d.server.credential (d.initial ω)) := by
  have exact := read_input_tail env.registry.handles hw en.book []
  rw [List.append_nil] at exact
  rw [readInput,exact]
  rfl

public theorem read_input (env : Conditional.Environment d plan en q)
    (hw : d.law.support ω) :
    ∃ cred, readInput (authorityInput d.game en.book ω) = some (d.publicInput ω,cred) ∧
      ∀ g ∈ (d.publicInput ω).directory, cred g.key = d.server.credential (d.initial ω) g.key :=
  ⟨_,read_input_exact env hw,fun _ _ => rfl⟩

end TlsAuthentication.Foundations.Authority.Machine
