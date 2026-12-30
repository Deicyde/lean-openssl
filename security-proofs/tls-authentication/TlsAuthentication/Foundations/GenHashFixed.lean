module

public import TlsAuthentication.Foundations.GenHashRound
public import TlsAuthentication.Foundations.GenHashHello
import all TlsAuthentication.Foundations.TranscriptObserved
import all tls.ClientComp

/-! # One fixed first-query program per supported section

The first response is copied directly, including the original
ClientHello in the retry case. The remaining tests concern only the
two transcript outputs. The choice of which rows belong together
need not be computable by this program.
-/

namespace TlsAuthentication.Foundations.Generator.Machine
open Targets Composition Experiment Circuit Spec.TlsConn Spec.TlsClient Recorder.Progress
open Origins.ShareCases (replay)

variable {Ω S : Type} {d : Deployment Ω S} {plan : ServicePlan S} {en : Enrollment Ω}
  {q : Resources} {u v : Ω} {xs : List Reply} {n : Nat} {bs : Bytes} {a : d.Attacker}
open Origins.SessionProduct (Split)
open Origins.TranscriptReplay (work select Fields Represents)
open Dictionary (nonce)

variable {P : Ω → Prop} {ε : Rat} {e : Advantages} {depth base : Nat}
open Origins (SignedOmission)
open Dictionary (Hit)
open Origins.TranscriptReplay (ObservedFields)
variable {z : Ω × Bytes} {part : Partition Ω} {side : Bool} {seed : Bytes}
  {seen : Bytes → Fields → Prop}


public theorem shared_context {A : Type} {key head : A → Bytes}
    (start : A) (len : ∀ t, (key t).length = 32)
    (all : ∀ t, Question d z (key t) (head t)) :
    ∃ pre post : Bytes, ∀ t, head t = pre ++ key t ++ post := by
  refine ⟨(head start).take 6,(head start).drop 38,?_⟩
  intro t
  obtain ⟨_,first⟩ := all t
  obtain ⟨_,second⟩ := all start
  obtain ⟨left,right,eq⟩ := hello_nonce (len t) (len start) first second
  rw [← left,← right]
  exact eq

@[expose] public noncomputable def response (known : Questions d plan en q a P seen)
    (hz : d.law.support z.1) (t : SectionRow d plan en q a P part side z) : Fields :=
  (known z hz t.val t.property.1 t.property.2.1).2.choose

public theorem response_valid (known : Questions d plan en q a P seen)
    (hz : d.law.support z.1) (t : SectionRow d plan en q a P part side z) :
    seen (nonce d a t.val) (response known hz t) ∧
      Question d z (nonce d a t.val) (response known hz t).first :=
  (known z hz t.val t.property.1 t.property.2.1).2.choose_spec

public theorem first_query (env : Conditional.Environment d plan en q)
    (known : Questions d plan en q a P seen) (hz : d.law.support z.1)
    (start : SectionRow d plan en q a P part side z) :
    ∃ r : Round, r.code = [] ∧ r.size ≤ hashBill q 16384 0 0 ∧
      ∀ t : SectionRow d plan en q a P part side z,
        Oracle.payload (gates (octets (nonce d a t.val)) r.code) r =
          (response known hz t).first := by
  have len (t : SectionRow d plan en q a P part side z) :=
    (known z hz t.val t.property.1 t.property.2.1).1
  have all (t : SectionRow d plan en q a P part side z) := (response_valid known hz t).2
  have low : 2^24 ≤ q.endpoint := Nat.le_trans env.cost.traffic
    (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _) env.cost.size.network))
  exact question_round low len (fun t => (all t).length env hz) (shared_context start len all)

@[expose] public def FinalOnly (known : Questions d plan en q a P seen) : Prop :=
  ∃ part : Partition Ω, ∀ z : Ω × Bytes, ∀ hz : d.law.support z.1,
    z.2.length = q.draws - 32 → ∀ side : Bool,
    Nonempty (SectionRow d plan en q a P part side z) →
    FinalWrites q (fun t : SectionRow d plan en q a P part side z => nonce d a t.val)
      (response known hz)

public theorem final_parts (env : Conditional.Environment d plan en q)
    (known : Questions d plan en q a P seen)
    (valid : ∀ bs out, seen bs out → Represents bs out)
    (test : FinalOnly known) : HashParts d plan en q a P := by
  obtain ⟨f,ok⟩ := test
  refine ⟨f,?_⟩
  rintro z hz length side ⟨u,hu,hit⟩
  let start : SectionRow d plan en q a P f side z := ⟨u,hu,hit⟩
  have len (t : SectionRow d plan en q a P f side z) :=
    (known z hz t.val t.property.1 t.property.2.1).1
  have low : 2^24 ≤ q.endpoint := Nat.le_trans env.cost.traffic
    (Nat.le_trans (Nat.le_add_right _ _) (Nat.le_trans (Nat.le_add_right _ _) env.cost.size.network))
  obtain ⟨p,price,win⟩ := query_game low len
    (fun t => valid _ _ (response_valid known hz t).1)
    (first_query env known hz start) (ok z hz length side ⟨start⟩)
  exact ⟨p,price,fun v hv yes => win ⟨v,hv,yes⟩⟩

end TlsAuthentication.Foundations.Generator.Machine
