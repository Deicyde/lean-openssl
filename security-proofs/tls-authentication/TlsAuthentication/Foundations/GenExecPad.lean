module

public import TlsAuthentication.Foundations.OfferTransfer
import all TlsAuthentication.Foundations.OfferTransfer
import all TlsAuthentication.Foundations.DrawOracle
import all TlsAuthentication.Foundations.DrawScript
import all TlsAuthentication.Foundations.Randomness
import all TlsAuthentication.Foundations.Oracle
import all tls.Random
import all HostComp

/-!
# Real generator responses under a longer fixed request schedule

The prefix already served by the game determines the initial circuit
input. Every additional oracle instruction can only append bits, even
when a later request stops the generator. If no requests remain the
readout receives exactly the prefix.
-/

namespace TlsAuthentication.Foundations.Generator.Machine
open Targets Circuit

variable {Ω S : Type} {d : Deployment Ω S} {u : Ω} {plan : ServicePlan S} {en : Enrollment Ω}
  {g last : Spec.TlsConn.Rng} {rs : List Receipt} {ms : List Oracle.Move}
  {ref : Bytes} {c : Oracle.Instruction}

attribute [local irreducible] Spec.TlsConn.Rng.setup Spec.TlsConn.Rng.draw Probe.aux

private theorem extends_input (d : Deployment Ω S) (u : Ω) (past : Bits)
    (s : State) (later : List Oracle.Instruction) :
    past <+: (later.foldl (advance d u false) (s,past)).2 := by
  induction later generalizing past s with
  | nil => exact ⟨[],List.append_nil _⟩
  | cons cmd later ih =>
    let step := query d u false s (Oracle.eval cmd past)
    obtain ⟨tail,eq⟩ := ih (past ++ step.2) step.1
    exact ⟨step.2 ++ tail,(List.append_assoc ..).symm.trans eq⟩

public theorem served_observation (run : Served d u g 0 0 rs last)
    (space : volume rs ≤ ref.length) (layout : rs.map Receipt.move <+: ms)
    (past : Bits) :
    ∃ tail : Bits, ((ms.map encodeRequest).foldl (advance d u false)
        (⟨g,0,0,ref,false⟩,past)).2 = past ++ responses false [] rs ++ tail ∧
      (rs.map Receipt.move = ms → tail = []) := by
  obtain ⟨extra,rfl⟩ := layout
  obtain ⟨j,n,exactRun⟩ := run.run space (route_emits rs false ref past)
  rw [List.map_append,List.foldl_append,exactRun,Generator.erase]
  by_cases empty : extra = []
  · subst extra
    exact ⟨[],(List.append_nil _).symm,fun _ => rfl⟩
  obtain ⟨tail,eq⟩ := extends_input d u (past ++ responses false [] rs)
    ⟨last,j,n,ref.drop (volume rs),false⟩ (extra.map encodeRequest)
  refine ⟨tail,eq.symm,?_⟩
  intro same
  exact (empty (List.append_cancel_left (same.symm.trans (List.append_nil _).symm))).elim

public theorem served_prefix
    (setup : (Spec.TlsConn.Rng.setup ⟨d.address,(d.publicInput u).epoch⟩
      (d.publicInput u).cfg).run.run (d.host u 0) = .done g)
    (run : Served d u g 0 0 rs last)
    (space : volume rs ≤ ref.length) (layout : rs.map Receipt.move <+: ms)
    (always : ∀ tail : Bits, Oracle.guess (Oracle.eval c
      (Probe.aux d plan en u ++ responses false [] rs ++ tail))) :
    Test d plan en u (route ms c) false ref := by
  obtain ⟨tail,eq,_⟩ := served_observation run space layout (Probe.aux d plan en u)
  simp only [Test,setup]
  rw [← Probe.aux]
  change Oracle.guess (Oracle.eval c (((ms.map encodeRequest).foldl (advance d u false)
    (⟨g,0,0,ref,false⟩,Probe.aux d plan en u)).2))
  rw [eq]
  exact always tail

public theorem served_exact
    (setup : (Spec.TlsConn.Rng.setup ⟨d.address,(d.publicInput u).epoch⟩
      (d.publicInput u).cfg).run.run (d.host u 0) = .done g)
    (run : Served d u g 0 0 rs last)
    (space : volume rs ≤ ref.length) (layout : rs.map Receipt.move = ms)
    (accept : Oracle.guess (Oracle.eval c (Probe.aux d plan en u ++ responses false [] rs))) :
    Test d plan en u (route ms c) false ref := by
  apply (run.route_test (plan := plan) (en := en) setup space layout false c).mpr
  rw [Generator.erase]
  exact accept

end TlsAuthentication.Foundations.Generator.Machine
