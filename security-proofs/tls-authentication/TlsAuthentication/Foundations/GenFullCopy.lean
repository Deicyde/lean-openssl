module

public import TlsAuthentication.Foundations.GenFullCopyRows

/-!
# Copy the initial and retry offers to their designated rows

Only the part containing the first host request needs matching bytes.
For an entirely pure pair of offers, the index is zero and the agreement
condition is vacuous.
-/

namespace TlsAuthentication.Foundations.Generator.Machine
open Targets Recorder.Progress Spec.TlsConn

variable {Ω S : Type} {d : Deployment Ω S} {u v : Ω} {post : Rng → Nat → Prop}
  {g h : Rng} {rs : List Receipt} {xs ys : List Reply}

public theorem copy_served (step : CopyStep ⟨d.address,(d.publicInput u).epoch⟩ post)
    (full : Populated g) (served : Served d u g 0 0 rs h)
    (epoch : (d.publicInput u).epoch = (d.publicInput v).epoch)
    (short : rs.length ≤ 2048) (width : ∀ x ∈ rs, 0 < x.count ∧ x.count < 2^16)
    (matchRows : rs.map Receipt.event = (xs ++ ys).map event)
    (limit : 2 ≤ d.limits.rounds)
    (agree : let env := Env.mk d.address (d.publicInput u).epoch
             let i := firstUse env g rs
             let k := if firstUse env g (offerRow 1 xs) = 0 then 2 else 1
             0 < i → i ≤ d.limits.rounds →
               ∀ j, j < d.limits.bytesPerPart → d.host u i .randomByte j = d.host v k .randomByte j) :
    Served d v g 0 0 (offerRow 1 xs ++ offerRow 2 ys) h := by
  refine copy_rows step full served epoch short width
    (matchRows.trans (offer_rows xs ys).symm) (copy_order limit) ?_
  unfold RowAgree
  dsimp only
  intro pos bound active
  rw [firstUse_offers active]
  exact agree pos bound

end TlsAuthentication.Foundations.Generator.Machine
