module

public import TlsAuthentication.Foundations.DigestCells
import all TlsAuthentication.Foundations.SessionUnion

/-!
# Spending the two original hash charges on a partition

The generator circuit covers all selected rows. Once the hash game's
independent advice is fixed, only the rows with that same public input,
credential map and service tape can be required. Those rows can be
partitioned in any way, with a separate work budget for each half.
-/

namespace TlsAuthentication.Foundations.Origins.DigestJoint
open Targets Composition Circuit Experiment Generator TranscriptReplay Spec.TlsConn
open Dictionary (nonce Hit Occurs)

variable {Ω S : Type} {d : Deployment Ω S} {plan : ServicePlan S} {en : Enrollment Ω}
  {q : Resources} {a : d.Attacker} {u : Ω} {P : Ω → Prop} {e : Advantages}

@[expose] public noncomputable def table (d : Deployment Ω S) (plan : ServicePlan S)
    (en : Enrollment Ω) (a : d.Attacker) (P : Ω → Prop) :=
  Oracle.Packed.keys d.law
    (fun u => Probe.aux d plan en u ++ true :: octets (nonce d a u)) P

@[expose] public def Same (d : Deployment Ω S) (plan : ServicePlan S) (u v : Ω) : Prop :=
  d.publicInput u = d.publicInput v ∧
    d.server.credential (d.initial u) = d.server.credential (d.initial v) ∧
    serviceTape d plan u = serviceTape d plan v

@[expose] public def splitBy (d : Deployment Ω S) (plan : ServicePlan S) (P : Ω → Prop)
    (f : Ω → Ω → Bool) (i : Bool) : Selection Ω :=
  fun z v => P v ∧ Same d plan z.1 v ∧ f z.1 v = i

@[expose] public def Fits (d : Deployment Ω S) (plan : ServicePlan S)
    (q : Resources) (a : d.Attacker) (P : Ω → Prop) (f : Ω → Ω → Bool) :=
  ∀ u, d.law.support u → ∀ i, ∀ v, d.law.support v → P v → Same d plan u v →
    f u v = i → costAt d plan q a (cell d plan q a (splitBy d plan P f i) (u,[])) ≤ q.work

public theorem partition (env : Conditional.Environment d plan en q)
    (gen : GeneratorSecurity d plan en q.generator e.generator)
    (hash : TranscriptHashSecurity (q.limits 1) e.hash)
    (sub : ∀ u, d.law.support u → P u → Event d plan q a u)
    (work : Dictionary.price q (table d plan en a P).length ≤ q.work)
    {f : Ω → Ω → Bool} (fits : Fits d plan q a P f) :
    d.law.probability P ≤ e.generator + 2 * e.hash := by
  let c := Dictionary.final q (table d plan en a P)
  let left := splitBy d plan P f false
  let right := splitBy d plan P f true
  have cover : d.law.probability P ≤ d.law.probability (CapturedNonce d plan en a (reads c)) := by
    apply Origins.event_le
    intro u hu hit
    obtain ⟨⟨v,last,t,b,w,done,cap,eq⟩,_⟩ := occurrence env hu (sub u hu hit)
    refine ⟨v,last,t,b,w,done,cap,?_⟩
    rw [eq]
    exact (Dictionary.accept _).mpr ⟨_,(Oracle.Packed.mem_keys _ _ _).mpr
      ⟨u,hu,rfl,hit⟩,fun _ _ => rfl⟩
  have ideal : (joint d q).probability (fun x => reads c (Probe.aux d plan en x.1) x.2.1) ≤
      e.hash + e.hash := by
    refine Origins.event_union _ ?_ (paid_bound env hash a left) (paid_bound env hash a right)
    rintro ⟨u,bs,rest⟩ hx yes
    obtain ⟨hu,len,_⟩ := (trial_support _ _ _).mp hx
    obtain ⟨key,mem,eq⟩ := (Dictionary.accept (q := q) (xs := table d plan en a P) _).mp yes
    obtain ⟨v,hv,rfl,hit⟩ := (Oracle.Packed.mem_keys _ _ _).mp mem
    have main := sub v hv hit
    obtain ⟨pub,keys,svc,tail⟩ := Dictionary.decode env hu hv (Dictionary.success_length len)
      (Dictionary.success_length (occurrence env hv main).2) eq
    have same : Same d plan u v := ⟨pub,keys,svc⟩
    have pay (i : Bool) (part : f u v = i) :
        Paid d plan q a (splitBy d plan P f i) (u,bs,rest) :=
      ⟨fits u hu i v hv hit same part,v,hv,⟨main,hit,same,part⟩,(Dictionary.nonce_eq tail).symm⟩
    cases part : f u v with
    | false => exact .inl (pay false part)
    | true => exact .inr (pay true part)
  have bound := Cancellation.captured env gen a c (Dictionary.eligible env.cost work)
  rw [show (2:Rat) = 1+1 by decide +kernel,Rat.add_mul,Rat.one_mul,Rat.add_comm e.generator]
  exact Rat.le_trans cover (Rat.le_trans bound (Rat.add_le_add_right.mpr ideal))

/-- Even allowing a different partition at each independent input, one
nonempty side must exceed the entire hash allowance, or the detector
cost comparison itself must fail. -/
public theorem expensive (env : Conditional.Environment d plan en q)
    (gen : GeneratorSecurity d plan en q.generator e.generator)
    (hash : TranscriptHashSecurity (q.limits 1) e.hash)
    (sub : ∀ u, d.law.support u → P u → Event d plan q a u)
    (high : e.generator + 2 * e.hash < d.law.probability P) :
    q.work < Dictionary.price q (table d plan en a P).length ∨
      ∀ f, ¬ Fits d plan q a P f := by
  by_cases fit : Dictionary.price q (table d plan en a P).length ≤ q.work
  · exact .inr fun _ good => Rat.not_le.mpr high (partition (e := e) env gen hash sub fit good)
  exact .inl (Nat.lt_of_not_ge fit)

end TlsAuthentication.Foundations.Origins.DigestJoint
