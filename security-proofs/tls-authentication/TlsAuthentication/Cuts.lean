module

public import TlsAuthentication.Operational
public import TlsAuthentication.Foundations.CaPathMix
public import TlsAuthentication.Foundations.SignBranches
public import TlsAuthentication.Foundations.SignBranchCell
public import TlsAuthentication.Foundations.DigestRecognition
public import TlsAuthentication.Foundations.SessionCutPriceCalibrated

/-!
# Construction criteria for the original four authentication reductions

These criteria use the same environment, games, resource vector and
recorder contract as the target. They are sufficient conditions. None
is inferred merely from the sizes of the local algorithms.
-/

namespace TlsAuthentication.Conditional
open Targets Composition Experiment Foundations Spec.TlsConn Spec.Tlsext
open Foundations.Origins Foundations.Generator.Dictionary
open Targets.Recorder (instrument actual)

variable {Ω S : Type} {d : Deployment Ω S} {plan : ServicePlan S} {en : Enrollment Ω}
  {q : Resources} {e : Advantages} {v : VerifiedImplementation d.address}
  {a : d.Attacker} {r : Recorder} {P : Ω → Prop} {flag : Bool}

/-- A single independent interval is enough. The dictionary can depend
on the seed, the host grid and all the other service coins. -/
@[expose] public def Narrow (d : Deployment Ω S) (plan : ServicePlan S) (en : Enrollment Ω)
    (P : Ω → Prop) (price : Rat) :=
  ∃ (i : Nat) (group : NamedGroup) (dict : ShareExact.ServiceOutside d → List Bytes),
    i < plan.slots ∧
    (∀ z, ((dict z).length : Rat) ≤ price * (256 : Rat) ^ Channel.serverWidth group) ∧
    ∀ u, d.law.support u → P u → ShareExact.serverCoins d i group u ∈
      dict (ShareExact.serviceOutside d plan en i group u)

public theorem Narrow.bound {price : Rat} (small : Narrow d plan en P price)
    (coins : IndependentCoins d plan en) : d.law.probability P ≤ price := by
  obtain ⟨i,g,dict,hi,few,cover⟩ := small
  apply Rat.not_lt.mp
  intro high
  obtain ⟨z,large⟩ := SessionCut.large_dictionary (ShareExact.server_split coins hi g) high dict cover
  exact Rat.not_le.mpr large (few z)

/-- A fixed test can recognize either kind of signed digest evidence.
The three alternatives allow different costs and kinds of error. -/
@[expose] public def DigestTest (d : Deployment Ω S) (plan : ServicePlan S) (en : Enrollment Ω)
    (q : Resources) (e : Advantages) (a : d.Attacker) (P : Ω → Prop) :=
  Narrow d plan en P (e.generator + 2 * e.hash) ∨
    DigestJoint.Recognized d plan en q a P ∨
    (∃ (t : Readout.TestRound d.limits) (s : DigestJoint.Selection Ω),
      DigestJoint.loss d plan en q a P t.check s ≤ e.hash) ∨
    (Generator.Dictionary.price q (DigestJoint.table d plan en a P).length ≤ q.work ∧
      ∃ f, DigestJoint.Fits d plan q a P f)

public theorem DigestTest.bound (test : DigestTest d plan en q e a P)
    (env : Environment d plan en q)
    (gen : GeneratorSecurity d plan en q.generator e.generator)
    (hash : TranscriptHashSecurity (q.limits 1) e.hash)
    (sub : ∀ u, d.law.support u → P u → DigestJoint.Event d plan q a u) :
    d.law.probability P ≤ e.generator + 2 * e.hash := by
  rcases test with few | ok | ⟨t,s,low⟩ | ⟨cost,f,fits⟩
  · exact few.bound env.coins
  · exact DigestJoint.recognized_bound (e := e) env gen hash sub ok
  · exact Rat.not_lt.mp (fun high => Rat.not_le.mpr
      (DigestJoint.uncovered (e := e) env gen hash sub high t.check (t.eligible env.cost) s) low)
  · exact DigestJoint.partition (e := e) env gen hash sub cost fits

/-- The actual divergence is needed in each component. On the prefix
component one can also use the same two hash games as for omissions. -/
@[expose] public def LinkTest (d : Deployment Ω S) (plan : ServicePlan S) (en : Enrollment Ω)
    (q : Resources) (e : Advantages) (a : d.Attacker) (j : SessionCut.Kind) :=
  Narrow d plan en (SessionCut.Piece d plan q a j)
      (SessionCut.fee e plan.slots q.shares (attempts d.limits) j) ∨
    (j = .prefixHash ∧ DigestTest d plan en q e a (SessionCut.Piece d plan q a j))

public theorem LinkTest.bound {j : SessionCut.Kind} (test : LinkTest d plan en q e a j)
    (env : Environment d plan en q)
    (gen : GeneratorSecurity d plan en q.generator e.generator)
    (hash : TranscriptHashSecurity (q.limits 1) e.hash) :
    d.law.probability (SessionCut.Piece d plan q a j) ≤
      SessionCut.fee e plan.slots q.shares (attempts d.limits) j := by
  rcases test with small | ⟨rfl,test⟩
  · exact small.bound env.coins
  · exact test.bound env gen hash (fun _ _ hit => .inr hit)

/-- Each carrier is a construction on supported inputs. The signature
construction may vary between the binding and omitted branches. -/
public structure Cuts (d : Deployment Ω S) (plan : ServicePlan S) (en : Enrollment Ω)
    (q : Resources) (e : Advantages) : Prop where
  authority : ∀ a z, Authority.Cut.Mixed d plan en q e a z ∨
    ∃ fields : List Bytes, fields.length ≤ 16384 ∧ ∀ u body key,
      d.law.support u → Authority.Cut.Source d plan q a z u body key →
      Authority.Cut.select (en.book u) (d.publicInput u).epoch body ∈ fields
  signing : ∀ a flag z, Signatures.Order.Registers.Branch d plan q a z flag ∨
    Signatures.Credit.Available d plan en q a z flag
  omission : ∀ a, DigestTest d plan en q e a (Hit d q a SignedOmission)
  link : ∀ a j, LinkTest d plan en q e a j

public theorem Cuts.sign (build : Cuts d plan en q e) (env : Environment d plan en q)
    (game : SignatureSecurity d.game plan.signCoins plan.slots
      (q.limits d.limits.rounds) e.signature) (flag : Bool) (a : d.Attacker) :
    d.law.probability (Signatures.Credit.Need d q a flag) ≤ e.signature := by
  apply Signatures.Credit.cell_average env.coins
  intro z
  rcases build.signing a flag z with output | balanced
  · exact Signatures.Credit.branch_demand_le env game output
  · exact Signatures.Credit.available_le env game balanced

public theorem remaining_of_cuts (build : Cuts d plan en q e) :
    Remaining d plan en v q e := by
  refine ⟨origins d plan,recording d,?_,?_,?_,?_⟩
  · intro env ca _ r hr
    rcases Authority.Cut.authorization_or_large env v hr e with ok | ⟨a,z,big⟩
    · exact ok
    rcases build.authority a z with mix | ⟨fields,len,all⟩
    · exact (big.no_mix env ca mix).elim
    obtain ⟨u,body,key,hu,src,miss⟩ := big.outside_fields env ca fields len
    exact (miss (all u body key hu src)).elim
  · intro env game r hr
    exact Signatures.Credit.signature env v hr (build.sign env game false)
  · intro env _ gen game hash r hr pki
    exact Signatures.Credit.transcript env pki hr (build.sign env game true)
      (fun a => (build.omission a).bound env gen hash (fun _ _ h => .inl h))
  · intro env errors gen hash exchange schedule finished record r hr
    rcases SessionCut.session_or_excess env errors gen hash exchange schedule finished record v hr with
      ok | ⟨a,_,_,j,high⟩
    · exact ok
    exact (Rat.not_le.mpr high.high ((build.link a j).bound env gen hash)).elim

public theorem complete_of_cuts (witness : Realizable d plan en v)
    (build : ∀ q e relay, Instance d plan en v q e relay → Cuts d plan en q e) :
    Complete d plan en v :=
  ⟨witness,fun q e relay h => full_from_six (remaining_of_cuts (build q e relay h)) h⟩

end TlsAuthentication.Conditional
