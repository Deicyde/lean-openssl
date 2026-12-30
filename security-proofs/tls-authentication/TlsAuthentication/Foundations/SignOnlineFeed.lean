module

public import TlsAuthentication.Foundations.SignWire
import all TlsAuthentication.Foundations.SignaturePayload
import all TlsAuthentication.Foundations.GeneratorProbe
import all tls.Wire.Presentation

/-!
# Live tape dimensions for the adaptive signing reduction

The public input is followed by the actual disclosure and signing replies.
The bounds include repeated disclosure, failure, early exit and padding.
They do not place an independent restriction on the oracle or the adversary.
-/

namespace TlsAuthentication.Foundations.Signatures.Order.Online
open Targets Targets.Recorder Circuit Composition Experiment Spec.TlsConn

variable {Ω S : Type} {d : Deployment Ω S} {plan : ServicePlan S} {en : Enrollment Ω}
  {q : Resources} {ω : Ω} {x : Observation} {a : d.Attacker} {z : Advice d}

private theorem field {A : Type} (f : A → Bits) (g : A) (gs : List A)
    (mem : g ∈ gs) : (f g).length ≤ (vectorBits f gs).length := by
  rw [vectorBits,List.length_append]
  apply Nat.le_trans _ (Nat.le_add_left _ _)
  induction gs with
  | nil => contradiction
  | cons h gs ih =>
    rw [List.flatMap_cons,List.length_append]
    rcases List.mem_cons.mp mem with rfl | back
    · exact Nat.le_add_right _ _
    exact Nat.le_trans (ih back) (Nat.le_add_left _ _)

private theorem disclosure (cost : Adequate d plan en q) (hw : d.law.support ω)
    {g : Grant} {sk : Bytes} (mem : g ∈ (d.publicInput ω).directory)
    (cred : d.server.credential (d.initial ω) g.key = some sk) :
    (true :: octets sk).length ≤ q.endpoint := by
  let encode := fun entry : Grant => match d.server.credential (d.initial ω) entry.key with
    | none => [false]
    | some secret => true :: octets secret
  have part := field encode g _ mem
  have eq : encode g = true :: octets sk := by simp [encode,cred]
  rw [eq] at part
  have whole := cost.size.material ω hw
  change ((_ ++ _ : Bits) ++ vectorBits encode (d.publicInput ω).directory).length +
    (serviceTape d plan ω).length ≤ q.endpoint at whole
  rw [List.length_append] at whole
  omega

public theorem reply_length (env : Conditional.Environment d plan en q) (hw : d.law.support ω)
    {i j : Nat} {m : Oracle.Move} {bs : Bits} {coins : Nat → Bytes}
    (ok : Answer d.server (d.initial ω) (d.publicInput ω) (d.game.log a ω x)
      coins plan.slots i m j bs) : bs.length ≤ q.endpoint := by
  have low := env.cost.traffic
  have high := env.cost.size.network
  cases ok with
  | idle => simp only [List.length_cons,List.length_nil]; omega
  | failed => simp only [List.length_cons,List.length_nil]; omega
  | reveal g sk lookup cred => exact disclosure env.cost hw (List.mem_of_getElem? lookup) cred
  | sign g op lookup key alg input logged =>
    obtain ⟨_,_,_,signed,_⟩ := Origins.signed_origin env.server a hw x logged
    obtain ⟨cv,_,_,eq⟩ := signed.output
    rw [eq]
    have size := Signatures.signature_length cv
    have head := Generator.Probe.header_bound cv.signature.items.length
    simp only [List.length_cons,octets,vectorBits,List.length_append,Generator.Probe.raw_length]
    omega

private theorem total_replies (env : Conditional.Environment d plan en q)
    (hw : d.law.support ω) {i : Nat} {rs : List Row} {coins : Nat → Bytes}
    (ok : ValidRows d.server (d.initial ω) (d.publicInput ω) (d.game.log a ω x)
      coins plan.slots i rs) (n : Nat) :
    (replies rs n).length ≤ rs.length * q.endpoint := by
  induction ok generalizing n with
  | nil => simp [replies]
  | cons ans _ ih =>
    cases n with
    | zero => simp [replies]
    | succ n =>
      simp only [replies,List.take_succ_cons,List.flatMap_cons,List.length_append,
        List.length_cons,Nat.succ_mul]
      rw [Nat.add_comm]
      exact Nat.add_le_add (ih n) (reply_length env hw ans)

public theorem feed_length (env : Conditional.Environment d plan en q)
    (hw : d.law.support ω) (hit : Cell d plan (instrument actual) q a z ω)
    (run : execute (spec d.address) (d.game.sample a ω).input = .done x) (i : Nat) :
    (feed d plan a ω x i).length ≤ q.endpoint * q.endpoint := by
  obtain ⟨fixed,_,y,done,yes,_⟩ := hit
  obtain rfl := Spec.Partial.done.inj (run.symm.trans done)
  have rows := actual_valid env hw fixed run yes
  have paid := total_replies env hw (pad rows (a.val.length - (actualRows d plan a ω x).length)) i
  change (replies (calls d plan a ω x) i).length ≤ (calls d plan a ω x).length * q.endpoint at paid
  rw [calls_length] at paid
  have publicSize := Registers.input_size env.cost hw
  have limit := env.cost.size.network
  have depth := a.property.1
  have room := Nat.mul_le_mul_right q.endpoint (by omega : a.val.length + 1 ≤ q.endpoint)
  rw [Nat.succ_mul] at room
  rw [feed,List.length_append]
  omega

end TlsAuthentication.Foundations.Signatures.Order.Online
