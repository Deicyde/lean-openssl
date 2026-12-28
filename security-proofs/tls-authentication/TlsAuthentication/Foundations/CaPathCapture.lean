module

public import TlsAuthentication.Foundations.CaPathSelect
public import TlsAuthentication.Foundations.AuthoritySubset

/-!
# The selected raw certificate on supported TLS executions

Each candidate belongs to a fresh, successful, non-overrun connection
with denied authorization. Fixing the independent tape and the CA
challenge uniquely determines its bytes, including the outer encoding.
-/

namespace TlsAuthentication.Foundations.Authority.Cut
open Targets Experiment Composition Spec.TlsConn
open Targets.Recorder (instrument actual)

public theorem captured {Ω S A : Type} {g : Game Ω S A} {books : Ω → Authority}
    {ω : Ω} {r : Recorder} {a : A} {x : Observation} {last : State} {t : Trace}
    {b : Wire} {w : Flight}
    (trust : TrustPolicy g books) (clock : g.Clock) (hw : g.law.support ω)
    (cap : Captured r g.address (g.sample a ω) x last t b w)
    (denied : ¬ (g.publicInput ω).Allows (g.publicInput ω).cfg.host w.key) :
    NewEdge (books ω) w.certificate.body.items w.key
      (select (books ω) (g.publicInput ω).epoch w.certificate.body.items) := by
  have time := g.validation_time r clock a ω x last t b w hw cap
  obtain ⟨_,_,_,_,_,_,checked,_⟩ := cap
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,accepted,_⟩ := checked
  rw [time] at accepted
  exact select_exact trust hw accepted denied

variable {Ω S : Type} {d : Deployment Ω S} {plan : ServicePlan S}
  {en : Enrollment Ω} {q : Resources} {a : d.Attacker} {z : Advice d}
  {ω : Ω} {raw x y : Bytes}

@[expose] public def Source (d : Deployment Ω S) (plan : ServicePlan S) (q : Resources)
    (a : d.Attacker) (z : Advice d) (ω : Ω) (body : Bytes) (key : Key) : Prop :=
  advice d plan ω = z ∧ ¬ Meter.Overrun d q.draws a ω ∧
  d.game.AtFlight (instrument actual) a (fun p _ _ _ w =>
    ¬ p.Allows p.cfg.host w.key ∧ w.certificate.body.items = body ∧ w.key = key) ω

public theorem Source.delivered {key : Key} (h : Source d plan q a z ω x key) :
    Delivered d plan q a z ω x := by
  obtain ⟨fixed,within,view,done,yes,_,last,t,b,w,cap,_,body,_⟩ := h
  exact ⟨fixed,within,view,done,yes,last,t,b,w,cap,body⟩

public theorem Source.new_edge (env : Conditional.Environment d plan en q)
    {key : Key} (h : Source d plan q a z ω x key) (hw : d.law.support ω) :
    x.length ≤ 16384 ∧ NewEdge (en.book ω) x key
      (select (en.book ω) (d.publicInput ω).epoch x) := by
  obtain ⟨_,_,view,done,_,_,last,t,b,w,cap,denied,rfl,rfl⟩ := h
  exact ⟨Recorder.captured_cap (Recorder.actual_advances _ _) done cap,
    captured env.trust env.clock hw cap denied⟩

/-- At the fixed advice, retain only enrollment inputs that arise from
a supported fresh denied capture. The surrounding law is still the
unconditioned CA experiment on enrollment, including its other tapes. -/
@[expose] public def Candidate (d : Deployment Ω S) (plan : ServicePlan S) (en : Enrollment Ω)
    (q : Resources) (a : d.Attacker) (z : Advice d) (ω : Ω) (raw : Bytes) : Prop :=
  ∃ u body key, d.law.support u ∧
    authorityInput d.game en.book u = authorityInput d.game en.book ω ∧
    Source d plan q a z u body key ∧ select (en.book u) (d.publicInput u).epoch body = raw

public theorem Candidate.unique (env : Conditional.Environment d plan en q)
    (left : Candidate d plan en q a z ω x) (right : Candidate d plan en q a z ω y) : x = y := by
  obtain ⟨u,b,k,hu,eq,one,rfl⟩ := left
  obtain ⟨v,c,l,hv,eq',two,rfl⟩ := right
  have same := fun i => congrArg (fun bs => Circuit.wire bs i) (eq.trans eq'.symm)
  have body := delivered_unique env a z hu hv same one.delivered two.delivered
  rw [body,env.registry.replay_book env.enrollment hu hv same,
    (env.registry.replay_input hu hv same).1]

public theorem Candidate.exact (env : Conditional.Environment d plan en q)
    (hit : Candidate d plan en q a z ω raw) (hw : d.law.support ω) :
    ∃ (body : Bytes) (key : Key), body.length ≤ 16384 ∧ NewEdge (en.book ω) body key raw := by
  obtain ⟨u,body,key,hu,eq,source,rfl⟩ := hit
  have same := env.registry.replay_book env.enrollment hu hw
    (fun i => congrArg (fun bs => Circuit.wire bs i) eq)
  obtain ⟨size,edge⟩ := source.new_edge env hu
  exact ⟨body,key,size,by rw [← same]; exact edge⟩

public theorem Candidate.win (env : Conditional.Environment d plan en q)
    (hit : Candidate d plan en q a z ω raw) (hw : d.law.support ω) :
    (en.book ω).Forgery raw := by
  obtain ⟨_,_,_,edge⟩ := hit.exact env hw
  exact edge.2.1

end TlsAuthentication.Foundations.Authority.Cut
