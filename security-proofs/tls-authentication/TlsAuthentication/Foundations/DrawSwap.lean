module

public import TlsAuthentication.Foundations.DrawRelabel
public import TlsAuthentication.Foundations.DrawLaw
import all TlsAuthentication.Targets.Client

/-!
# One fixed oracle query covers arbitrary first-connect positions

The transposition fixes setup and is its own inverse, even off support.
The server and enrollment are preserved. There is no charge per possible
position and no conditioning on the event that the handshake succeeds.
-/

namespace TlsAuthentication.Foundations.Generator
open Targets Composition Experiment Circuit Spec.TlsConn

variable {Ω S : Type} {d : Deployment Ω S} {plan : ServicePlan S}
  {en : Enrollment Ω} {q : Resources} {a : d.Attacker}

private def flipRows {n : Nat} (x y j : Fin n) : Fin n :=
  if j = x then y else if j = y then x else j

private theorem twice {n : Nat} (x y j : Fin n) : flipRows x y (flipRows x y j) = j := by
  by_cases h : x = y
  · subst y; unfold flipRows; split <;> simp_all
  by_cases a : j = x
  · subst j; simp [flipRows,Ne.symm h]
  by_cases b : j = y
  · subst j; simp [flipRows,Ne.symm h]
  simp [flipRows,a,b]

private def selected (d : Deployment Ω S) (en : Enrollment Ω) (a : d.Attacker)
    (seed : Bytes) (initial : S) (fallback : Fin (d.limits.rounds+1)) :
    Fin (d.limits.rounds+1) :=
  let k := indexFor d en a seed initial
  if h : 0 < k ∧ k ≤ d.limits.rounds then ⟨k,Nat.lt_succ_of_le h.2⟩ else fallback

private theorem selected_positive {k : Fin (d.limits.rounds+1)}
    (pos : 0 < k.val) (seed : Bytes) (initial : S) :
    0 < (selected d en a seed initial k).val := by
  dsimp only [selected]
  split
  · rename_i h; exact h.1
  · exact pos

public theorem aux_eq {u v : Ω} (reg : Registered d en)
    (hu : d.law.support u) (hv : d.law.support v) (seed : en.seed u = en.seed v)
    (initial : d.initial u = d.initial v) :
    Probe.aux d plan en u = Probe.aux d plan en v := by
  have profile : d.publicInput u = d.publicInput v := by
    have eq := congrArg (fun x => (en.generate x).1) seed
    rwa [reg.sampled u hu,reg.sampled v hv] at eq
  unfold Probe.aux authorityInput Enrollment.book serviceTape
  simp only [Deployment.game,seed,profile,initial]

@[expose] public def CapturedNonce (d : Deployment Ω S) (plan : ServicePlan S)
    (en : Enrollment Ω) (a : d.Attacker) (P : Bits → Bytes → Prop) (ω : Ω) : Prop :=
  ∃ view last t b w,
    Composition.execute (spec d.address) (d.game.sample a ω).input = .done view ∧
    Captured (Recorder.instrument Recorder.actual) d.address (d.game.sample a ω) view last t b w ∧
    P (Probe.aux d plan en ω) (Origins.firstRandom b)

public theorem transport_bound (env : Conditional.Environment d plan en q)
    (a : d.Attacker) (P : Bits → Bytes → Prop) {k : Nat} (positive : 0 < k)
    (limit : k ≤ d.limits.rounds) :
    d.law.probability (CapturedNonce d plan en a P) ≤
      d.law.probability (fun ω => ∃ bs, P (Probe.aux d plan en ω) bs ∧ FirstRequest d ω bs k) := by
  let dst : Fin (d.limits.rounds+1) := ⟨k,Nat.lt_succ_of_le limit⟩
  let src := fun seed initial => selected d en a seed initial dst
  let swap := fun seed initial (g : HostGrid d) i => g (flipRows dst (src seed initial) i)
  apply env.coins.host_relabel swap
  · intro seed initial g
    funext i
    exact congrArg g (twice _ _ i)
  rintro u v hu hv seed initial eq ⟨view,last,t,b,w,done,cap,hit⟩
  refine ⟨Origins.firstRandom b,?_,transported_request env positive limit hu hv seed ?_ ?_ done cap⟩
  · rw [← aux_eq env.registry hu hv seed initial]
    exact hit
  · intro j hj
    let z : Fin (d.limits.rounds+1) := ⟨0,Nat.succ_pos _⟩
    have left : z ≠ dst := fun h => (Nat.ne_of_lt positive) (congrArg Fin.val h)
    have right : z ≠ src (en.seed u) (d.initial u) := fun h =>
      Nat.ne_of_lt (selected_positive (en := en) (a := a) (k := dst) positive _ _)
        (congrArg Fin.val h)
    have cell := congrFun (congrFun eq z) ⟨j,hj⟩
    simp only [swap,flipRows,ite_eq_right left,ite_eq_right right] at cell
    exact cell
  · intro i pos bound chosen j hj
    have cell := congrFun (congrFun eq dst) ⟨j,hj⟩
    subst i
    simp only [swap,flipRows,ite_true,src,selected,dite_eq_left (And.intro pos bound)] at cell
    exact cell

end TlsAuthentication.Foundations.Generator
