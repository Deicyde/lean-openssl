module

public import TlsAuthentication.Foundations.DrawOracle
public import TlsAuthentication.Foundations.NonceTape
import all tls.Random
import all HostComp

/-!
# Erasure of the replacement tape on the real side

The public responses agree even if setup or a later draw fails. The
player is adaptive and can send malformed, repeated or late requests.
-/

namespace TlsAuthentication.Foundations.Generator
open Targets Circuit Composition Experiment

variable {Ω S : Type} {d : Deployment Ω S} {ω : Ω}

attribute [local irreducible] Spec.TlsConn.Rng.draw

private def Same (s t : State) : Prop :=
  s.rng = t.rng ∧ s.part = t.part ∧ s.used = t.used ∧
  s.ideal.length = t.ideal.length ∧ s.stopped = t.stopped

private theorem query_same {s t : State} (h : Same s t) (u : Oracle.Move) :
    Same (query d ω false s u).1 (query d ω false t u).1 ∧
      (query d ω false s u).2 = (query d ω false t u).2 := by
  obtain ⟨g,i,n,a,z⟩ := s
  obtain ⟨g',i',n',b,z'⟩ := t
  simp only [Same] at h
  obtain ⟨rfl,rfl,rfl,l,rfl⟩ := h
  simp only [query, l, Id.run, pure, Pure.pure, Bool.false_eq_true, ↓reduceIte]
  split
  · simp [Same,l]
  split
  · repeat' first | (solve | simp [Same,l]) | split
  · simp [Same,l]

private theorem path_same {s t : State} (h : Same s t)
    (us : List Oracle.Instruction) (past : Bits) :
    (us.foldl (advance d ω false) (s,past)).2 =
      (us.foldl (advance d ω false) (t,past)).2 := by
  induction us generalizing s t past with
  | nil => rfl
  | cons u us ih =>
    obtain ⟨states,answer⟩ := query_same (d := d) (ω := ω) h (Oracle.eval u past)
    rw [List.foldl_cons,List.foldl_cons]
    simp only [advance,answer]
    exact ih states _

public theorem real_tape_iff {xs ys : Bytes} (len : xs.length = ys.length)
    (d : Deployment Ω S) (plan : ServicePlan S) (en : Enrollment Ω) (ω : Ω)
    (p : Oracle.Player) :
    Test d plan en ω p false xs ↔ Test d plan en ω p false ys := by
  unfold Test
  dsimp only
  split
  · exact Iff.rfl
  · rename_i rng _
    have h := path_same (d := d) (ω := ω) (s := ⟨rng,0,0,xs,false⟩)
      (t := ⟨rng,0,0,ys,false⟩) ⟨rfl,rfl,rfl,len,rfl⟩ p.queries (Probe.aux d plan en ω)
    exact iff_of_eq (congrArg (fun b => Oracle.guess (Oracle.eval p.final b)) h)

/-- Eliminate the independent extension on the real side with no
restriction on the choice of distinguisher or on the deployment. -/
public theorem real_gap {plan : ServicePlan S} {en : Enrollment Ω}
    {l : Limits} {ε : Rat} {Ξ : Type} {law : Law Ξ} {project : Ξ → Ω}
    {coins : Ξ → Bytes} {p : Oracle.Player} {ref : Bytes}
    (gen : GeneratorSecurity d plan en l ε)
    (joint : Product d.law law project coins l.bytesPerPart)
    (fits : Oracle.Eligible l p) (len : ref.length = l.bytesPerPart) :
    Oracle.Gap (d.law.probability (fun ω => Test d plan en ω p false ref))
      (law.probability (fun x => Test d plan en (project x) p true (coins x))) ε := by
  have eq : d.law.probability (fun ω => Test d plan en ω p false ref) =
      law.probability (fun x => Test d plan en (project x) p false (coins x)) := by
    rw [← joint.2.1]
    exact law.probability_congr fun x hx =>
      real_tape_iff (len.trans (joint.1.1 x hx).symm) _ _ _ _ _
  rw [eq]
  exact gen law project coins joint p fits

end TlsAuthentication.Foundations.Generator
