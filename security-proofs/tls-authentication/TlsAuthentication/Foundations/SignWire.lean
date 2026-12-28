module

public import TlsAuthentication.Foundations.SignWireTrial

/-!
# A signature reduction from actual network registers

Only the public input is visible to the resulting player. The two field
layouts and the fixed past reply tapes are chosen once for a given
advice value. No bound on the number of possible signed messages or
signatures is needed. The sufficient test uses the real game verifier.
-/

namespace TlsAuthentication.Foundations.Signatures.Order.Registers
open Targets Targets.Recorder Circuit Authority Composition Experiment

variable {l : Limits} {q : Resources} {Ω S : Type} {d : Deployment Ω S}
  {plan : ServicePlan S} {en : Enrollment Ω} {a : d.Attacker} {z : Advice d}
  {r : Recorder} {ω : Ω} {ε : Rat}

/-- The tuple need not reproduce the captured flight. Any verified
directory entry suffices because the signing and disclosure logs are empty. -/
@[expose] public def Verified (p : PublicInput) (m : Oracle.Move) : Prop :=
  ∃ entry alg, p.directory[m.index]? = some entry ∧
    scheme m.tag = some alg ∧ Accepts entry.key alg m.left m.right

/-- The exact internal register result, with out-of-bounds reads set
to zero. This definition does not refer to the compiled player. -/
@[expose] public def Trial.registers (t : Trial l q) (pub : Bits) : Oracle.Move :=
  output t.left.round t.right.round t.left.fields t.right.fields
    (Exact.tape t.left.pins pub) (Exact.tape t.right.pins pub)

@[expose] public def Trial.Success (t : Trial l q) (p : PublicInput) : Prop :=
  Verified p (t.registers (initialBits p))

public theorem Trial.registers_eq (t : Trial l q) {pub : Bits} (size : pub.length ≤ q.endpoint)
    (left : t.left.Aligned pub) (right : t.right.Aligned pub) :
    t.registers pub = t.move pub :=
  (compiled_output _ _ _ _ _ _ pub).symm.trans (t.read size left right)

public theorem Trial.success_iff (t : Trial l q) {p : PublicInput}
    (size : (initialBits p).length ≤ q.endpoint)
    (left : t.left.Aligned (initialBits p)) (right : t.right.Aligned (initialBits p)) :
    t.Success p ↔ Verified p (t.move (initialBits p)) := by
  rw [Success,t.registers_eq size left right]

public theorem Trial.win_iff (t : Trial d.limits q) (plan : ServicePlan S) (ω : Ω) :
    Wins d plan t.player ω ↔ t.Success (d.publicInput ω) := by
  unfold Wins Win
  have eq (X : Type) (step : X → Oracle.Move → X × Bits) (s : X) (input : Bits) :
      Oracle.run t.player input step s = (s,t.registers input) :=
    congrArg (Prod.mk s) (compiled_output _ _ _ _ _ _ input)
  rw [eq]
  constructor
  · rintro ⟨entry,alg,atIndex,scheme,_,_,ok⟩
    exact ⟨entry,alg,atIndex,scheme,ok⟩
  rintro ⟨entry,alg,atIndex,scheme,ok⟩
  exact ⟨entry,alg,atIndex,scheme,List.not_mem_nil,List.not_mem_nil,ok⟩

public theorem input_size (cost : Adequate d plan en q) (hw : d.law.support ω) :
    (initialBits (d.publicInput ω)).length ≤ q.endpoint := by
  have size := cost.size.material ω hw
  simp only [authorityInput,Deployment.game,List.length_append] at size
  omega

public theorem Trial.copied (t : Trial d.limits q) (cost : Adequate d plan en q)
    (hw : d.law.support ω) {v : Observation} {last : Spec.TlsConn.State} {tr : Trace}
    {b : Wire} {w : Flight} (cap : Captured r d.address (d.game.sample a ω) v last tr b w)
    (left : t.left.Aligned (initialBits (d.publicInput ω)))
    (right : t.right.Aligned (initialBits (d.publicInput ω)))
    (copy : Copies (d.publicInput ω) w (t.move (initialBits (d.publicInput ω)))) :
    t.Success (d.publicInput ω) := by
  obtain ⟨_,_,_,_,_,entry,alg,atIndex,_,scheme,ok⟩ := copies_verified cap copy
  exact (t.success_iff (input_size cost hw) left right).mpr ⟨entry,alg,atIndex,scheme,ok⟩

/-- Applies to all actual required inputs of this attacker and advice,
including the omitted-ServerHello branch. -/
@[expose] public def Exposed (d : Deployment Ω S) (plan : ServicePlan S)
    (q : Resources) (r : Recorder) (a : d.Attacker) (z : Advice d) : Prop :=
  ∃ t : Trial d.limits q, ∀ u, d.law.support u → Cell d plan r q a z u →
    t.Success (d.publicInput u)

public theorem covers (cost : Adequate d plan en q) (h : Exposed d plan q r a z) :
    Covers d plan en q r a z := by
  obtain ⟨t,works⟩ := h
  exact covers_same ⟨t.player,t.eligible cost,
    fun u hu hit => (t.win_iff plan u).mpr (works u hu hit)⟩

/-- Concrete sufficient condition using the terminal action on the
verified adaptive trace. No assertion is made about unselected traces. -/
public theorem of_policy (env : Conditional.Environment d plan en q)
    (t : Trial d.limits q)
    (appears : ∀ u, d.law.support u → Cell d plan (instrument actual) q a z u →
      let pub := initialBits (d.publicInput u)
      t.left.Aligned pub ∧ t.right.Aligned pub ∧
      t.move pub = policy d plan a z a.val.length
        (wire (Synthesis.tape d plan q a z a.val.length u))) :
    Exposed d plan q (instrument actual) a z := by
  refine ⟨t,?_⟩
  intro u hu hit
  obtain ⟨left,right,eq⟩ := appears u hu hit
  have keep := hit
  obtain ⟨adv,_,x,run,yes,_,last,tr,b,w,cap,allowed,_⟩ := hit
  have recd : Recorded d plan a z u x w := ⟨hu,adv,run,yes,last,tr,b,cap⟩
  apply t.copied env.cost hu cap left right
  rw [eq,Synthesis.tape_eq _ keep run]
  exact policy_final env recd allowed

public theorem excluded_by_excess (cost : Adequate d plan en q)
    (h : Synthesis.Excess d plan en q ε a z) :
    ¬ Exposed d plan q (instrument actual) a z :=
  fun yes => h.noPlayer (covers cost yes)

end TlsAuthentication.Foundations.Signatures.Order.Registers
