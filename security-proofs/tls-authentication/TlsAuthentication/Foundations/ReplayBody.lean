module

public import TlsAuthentication.Foundations.ReplayClient
public import TlsAuthentication.Foundations.ReplayCount

/-!
# Finite synthesis of the certificate body for the actual reference driver

For fixed independent advice, only enrollments with a required capture
receive rows. An optional filter lets a reduction demand a body on even
fewer runs. The cost bound includes self-delimiting wire addresses.
-/

namespace TlsAuthentication.Foundations.Authority
open Targets Composition Experiment Spec.TlsConn

variable {Ω S : Type} {d : Deployment Ω S} {plan : ServicePlan S}
  {en : Enrollment Ω} {q : Resources} {e : Advantages}

@[expose] public def Delivered (d : Deployment Ω S) (plan : ServicePlan S)
    (q : Resources) (a : d.Attacker) (z : Advice d) (ω : Ω) (body : Bytes) : Prop :=
  advice d plan ω = z ∧ ¬ Meter.Overrun d q.draws a ω ∧
    ∃ view, Composition.execute (spec d.address) (d.game.sample a ω).input = .done view ∧
      (Call.connect, Result.ret 1) ∈ view.log ∧
      ∃ last t b w, Captured (Recorder.instrument Recorder.actual) d.address
        (d.game.sample a ω) view last t b w ∧ w.certificate.body.items = body

public theorem delivered_unique (env : Conditional.Environment d plan en q)
    (a : d.Attacker) (z : Advice d) {u v : Ω} (hu : d.law.support u) (hv : d.law.support v)
    (same : ∀ i, Circuit.wire (authorityInput d.game en.book u) i =
      Circuit.wire (authorityInput d.game en.book v) i)
    {x y : Bytes} (left : Delivered d plan q a z u x) (right : Delivered d plan q a z v y) :
    x = y := by
  obtain ⟨fix,_,_,done,_,_,_,_,_,cap,rfl⟩ := left
  obtain ⟨fix',_,_,done',_,_,_,_,_,cap',rfl⟩ := right
  obtain ⟨_,_,_,_,rfl,_⟩ := replay_flight env a hu hv same (fix.trans fix'.symm) done done' cap cap'
  rfl

@[expose] public noncomputable def tableCost (d : Deployment Ω S) (en : Enrollment Ω)
    (q : Resources) (R : Ω → Bytes → Prop) : Nat :=
  Lookup.budget q.endpoint 16384 (ReplayTable.rowCount d.law (authorityInput d.game en.book) R) + 54

/-- No bound on the cost of executing TLS is assumed. The size here
is that of the charged circuit, before comparing it to the game limit. -/
public theorem synthesize (env : Conditional.Environment d plan en q)
    (a : d.Attacker) (z : Advice d) (R : Ω → Bytes → Prop)
    (only : ∀ ω x, R ω x → Delivered d plan q a z ω x) :
    ∃ replay : Extract.Replay, replay.size + 54 ≤ tableCost d en q R ∧
      ∀ ω, d.law.support ω → ∀ x, R ω x → x <+: replay.bytes (authorityInput d.game en.book ω) := by
  have fits (ω : Ω) (hw : d.law.support ω) :
      (authorityInput d.game en.book ω).length ≤ q.endpoint :=
    Nat.le_trans (Nat.le_add_right _ _) (env.cost.size.material ω hw)
  have outputs (ω : Ω) (_ : d.law.support ω) (x : Bytes) (hx : R ω x) : x.length ≤ 16384 := by
    obtain ⟨_,_,_,done,_,_,_,_,_,cap,rfl⟩ := only ω x hx
    exact Recorder.captured_cap (Recorder.actual_advances _ _) done cap
  obtain ⟨r,size,cover⟩ := ReplayTable.exists_replay d.law (authorityInput d.game en.book)
    R q.endpoint 16384 fits outputs (fun _ _ hu hv same _ _ one two =>
      delivered_unique env a z hu hv same (only _ _ one) (only _ _ two))
  exact ⟨r,Nat.add_le_add_right size _,cover⟩

/-- A per-attacker, per-advice sufficient bound, including the offset decoder. -/
public theorem body_of_cost (env : Conditional.Environment d plan en q)
    (work : ∀ a z, tableCost d en q (Delivered d plan q a z) ≤ q.work) :
    BodyReplay d plan en q := by
  intro a z
  obtain ⟨r,price,ok⟩ := synthesize env a z (Delivered d plan q a z) (fun _ _ => id)
  refine ⟨r,Nat.le_trans price (work a z),?_⟩
  intro ω hw fixed within view done yes last t b w cap
  exact ok ω hw _ ⟨fixed,within,view,done,yes,last,t,b,w,cap,rfl⟩

/-- The uniform estimate ignores all restrictions on output rows. -/
@[expose] public noncomputable def fullPrice (d : Deployment Ω S) (en : Enrollment Ω)
    (q : Resources) : Nat :=
  Lookup.budget q.endpoint 16384
    (ReplayTable.inputCount d.law (authorityInput d.game en.book)) + 54

public theorem cost_le_full (R : Ω → Bytes → Prop) :
    tableCost d en q R ≤ fullPrice d en q :=
  Nat.add_le_add_right (Lookup.budget_mono (ReplayTable.rowCount_le_inputs _ _ _)) _

/-- Every environment admits a finite replay. Changing the work limit
does not change which executions are metered. -/
public theorem finite_body (env : Conditional.Environment d plan en q) :
    BodyReplay d plan en {q with work := fullPrice d en q} := by
  intro a z
  obtain ⟨r,price,ok⟩ := synthesize env a z (Delivered d plan q a z) (fun _ _ => id)
  refine ⟨r,Nat.le_trans price (cost_le_full _),?_⟩
  intro ω hw fixed within view done yes last t b w cap
  exact ok ω hw _ ⟨fixed,within,view,done,yes,last,t,b,w,cap,rfl⟩

public theorem authorization_of_cost (env : Conditional.Environment d plan en q)
    (work : ∀ a z, tableCost d en q (Delivered d plan q a z) ≤ q.work)
    (ca : AuthorityIntegrity d.game en.book (q.limits 0) e.authority)
    (v : VerifiedImplementation d.address) (r : Recorder) (hr : Recording d r) :
    d.game.AuthorizationBound r (budget d v plan q e) :=
  authorization_of_body env (body_of_cost env work) ca v r hr

end TlsAuthentication.Foundations.Authority
