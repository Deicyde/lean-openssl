module

public import TlsAuthentication.Foundations.SignHandleIndex
import all TlsAuthentication.Foundations.SignOnlineContext

/-!
# Compiling the terminal answer up to key alias

The captured message is always present. The left circuit supplies the
scheme, digest width, digest and selected directory row. The independently
priced right circuit supplies the signature.
-/

namespace TlsAuthentication.Foundations.Signatures.Order.Source
open Targets Targets.Recorder Circuit Composition Experiment Online Spec.TlsConn

variable {Ω S : Type} {d : Deployment Ω S} {plan : ServicePlan S}
  {en : Enrollment Ω} {q : Resources} {a : d.Attacker} {z : Advice d}
  {r s : Round} {pins more : List Nat} {u : Ω} {c : Nat}

@[expose] public def Body (src : Supported d plan q a z → Bits) : Prop :=
  Available src 3 (fun v => (needed a.val.length v).tag) ∧
  (∃ i, ∀ v, wire (src v) i = ((needed a.val.length v).left.length == 146)) ∧
  ∀ j : Fin 48, ∀ b : Fin 8, ∃ i, ∀ v, ∀ h : 98+j.val < (needed a.val.length v).left.length,
    wire (src v) i = ((needed a.val.length v).left[98+j.val]'h).toNat.testBit b.val

@[expose] public def Terminal (d : Deployment Ω S) (plan : ServicePlan S)
    (q : Resources) (a : d.Attacker) (z : Advice d) : Prop :=
  ∃ left right : Output d.limits q,
    ∀ ω, d.law.support ω → Cell d plan (instrument Recorder.actual) q a z ω →
      ∀ x, execute (spec d.address) (d.game.sample a ω).input = .done x →
      let m := Oracle.eval ⟨left.result,right.result⟩ (feed d plan a ω x a.val.length)
      let n := atRound d plan a z ω x a.val.length
      m.tag = n.tag ∧ keyAt (d.publicInput ω) m.index = keyAt (d.publicInput ω) n.index ∧
        m.left = n.left ∧ m.right = n.right

private theorem present (env : Conditional.Environment d plan en q)
    (v : Supported d plan q a z) : (needed a.val.length v).left.length ≠ 0 := by
  obtain ⟨v,hw,hit⟩ := v
  have cell := hit
  obtain ⟨fixed,_,x,run,yes,_,last,t,b,w,cap,allow,_⟩ := hit
  have trace : Recorded d plan a z v x w := ⟨hw,fixed,run,yes,last,t,b,cap⟩
  rw [needed,live,Synthesis.tape_eq _ cell run,(policy_final env trace allow).2.1]
  have h := signed_length cap
  omega

public theorem terminal_body (env : Conditional.Environment d plan en q)
    (pr : r.size ≤ d.limits.work) (ps : s.size ≤ d.limits.work)
    (body : Body (lines r pins (live a.val.length : Supported d plan q a z → Bits)))
    (signature : Packet (lines s more (live a.val.length : Supported d plan q a z → Bits))
      65535 (fun v => (needed a.val.length v).right))
    (idx : Supported d plan q a z → Nat)
    (has : Available (lines r pins (live a.val.length)) (q.endpoint.log2+1) idx)
    (good : ∀ v, keyAt (d.publicInput v.val) (idx v) =
      keyAt (d.publicInput v.val) (needed a.val.length v).index) :
    Terminal d plan q a z := by
  let m := fun v => { needed a.val.length v with index := idx v }
  obtain ⟨active,high⟩ := constant r pins (live a.val.length : Supported d plan q a z → Bits) true
  obtain ⟨tag,⟨wide,hwide⟩,digest⟩ := body
  have req : DigestRequest q (lines r pins (live a.val.length)) m := by
    refine ⟨tag,has,⟨active,wide,fun v => ⟨?_,hwide v⟩⟩,digest⟩
    simp only [m,high,bne_iff_ne.mpr (present env v)]
  have small (v : Supported d plan q a z) : idx v ≤ q.endpoint := by
    obtain ⟨_,_,hk⟩ := selected env v
    obtain ⟨_,atRow,_⟩ := keyAt_eq.mp ((good v).trans hk)
    exact Nat.le_trans (Nat.le_of_lt (List.getElem?_eq_some_iff.mp atRow).choose)
      (directory_length env.cost v.property.1)
  obtain ⟨left,right,final⟩ := make_answer (l := d.limits)
    (req.expand (format_needed env (Nat.le_refl _))) signature
    (fun v => ⟨(terminal_size env v).1,small v,(terminal_size env v).2.2⟩)
    (live_size env _) pr ps
  refine ⟨left,right,?_⟩
  intro ω hw hit x run
  let v : Supported d plan q a z := ⟨ω,hw,hit⟩
  have same : live a.val.length v = feed d plan a ω x a.val.length := Synthesis.tape_eq _ hit run
  simp only [atRound,← same,final]
  exact ⟨rfl,good v,rfl,rfl⟩

/-- No lookup gates or choice of a canonical alias is required for one active slot. -/
public theorem terminal_one_slot (env : Conditional.Environment d plan en q)
    (hu : d.law.support u)
    (unique : ∀ g ∈ (d.publicInput u).directory, activeAt (d.publicInput u) g →
      g.certificateIndex = c)
    (pr : r.size ≤ d.limits.work) (ps : s.size ≤ d.limits.work)
    (body : Body (lines r pins (live a.val.length : Supported d plan q a z → Bits)))
    (signature : Packet (lines s more (live a.val.length : Supported d plan q a z → Bits))
      65535 (fun v => (needed a.val.length v).right)) :
    Terminal d plan q a z := by
  obtain ⟨i,_,ok⟩ := one_slot env hu unique
  refine terminal_body env pr ps body signature (fun _ => i)
    (fun j => constant r pins _ (i.testBit j.val)) ?_
  intro v
  obtain ⟨k,allow,eq⟩ := selected env v
  exact (ok v.val v.property.1 k allow).trans eq.symm

end TlsAuthentication.Foundations.Signatures.Order.Source
