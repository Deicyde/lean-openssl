module

public import TlsAuthentication.Foundations.SignStageRoute
import all TlsAuthentication.Foundations.SignGatesColumns
import all TlsAuthentication.Foundations.SignRunHead
import all TlsAuthentication.Foundations.SignObsFields
import all TlsAuthentication.Foundations.SignObsCompile
import all TlsAuthentication.Foundations.SignBitsFields
import all TlsAuthentication.Foundations.SignBitsLogic
import all TlsAuthentication.Foundations.SignBitsClamp
import all TlsAuthentication.Foundations.SignOnlineBill

/-! # Dispatch every non-service query with five wire reads -/

namespace TlsAuthentication.Foundations.Signatures.Order.Observed
open Targets Circuit Authority.Lookup BitsTest
open Authority.Machine (stack roundCode)
open Authority.Exact (atGate)
open Authority.Machine (Components Responds compute_suffix gate_count_fee trim_prefix)
open Authority.Packet.Fragments (fee)
open Online (Supported live needed)

variable {Ω S A : Type} {d : Deployment Ω S} {plan : ServicePlan S} {en : Enrollment Ω}
  {q : Resources} {a : d.Attacker} {z : Advice d} {depth base i : Nat}
  {row : A → Supported d plan q a z} {codes : Components}

variable {r : Round} {src : A → Bits} {past : A → Option Bits} {first extra : Code}

variable {m : A → Oracle.Move} {check : A → Prop}

/-- On an idle branch even the index is ignored. -/
public theorem idle_columns (idle : ∀ u, check u → (m u).tag = 7)
    {f : Bit A} (hf : f ∈ controls q m) :
    BitsTest.Reads src f.value depth (fun u => f.check u ∧ check u) := by
  rcases List.mem_append.mp hf with fixed | body
  · rcases List.mem_append.mp fixed with tag | index
    · obtain ⟨j,rfl⟩ := List.mem_ofFn.mp tag
      apply constant_bit (Nat.testBit 7 j.val)
      exact fun u hu => congrArg (fun n : Nat => n.testBit j.val) (idle u hu.2)
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp index
    exact constant_bit false fun u hu => (hu.1.1 (idle u hu.2)).elim
  obtain ⟨b,_,rfl⟩ := List.mem_map.mp body
  exact constant_bit false fun u hu => (hu.1.1.1 (idle u hu.2)).elim

/-- The complete disclosure response uses one bit of the directory index
per output. The public directory may contain aliases. -/
public theorem reveal_columns (reveal : ∀ u, check u → (m u).tag = 6)
    (idx : ∀ k, ∃ j, ∀ u, check u → wire (src u) j = (m u).index.testBit k)
    {f : Bit A} (hf : f ∈ controls q m) :
    BitsTest.Reads src f.value 1 (fun u => f.check u ∧ check u) := by
  rcases List.mem_append.mp hf with fixed | body
  · rcases List.mem_append.mp fixed with tag | index
    · obtain ⟨j,rfl⟩ := List.mem_ofFn.mp tag
      apply constant_bit (Nat.testBit 6 j.val)
      exact fun u hu => congrArg (fun n : Nat => n.testBit j.val) (reveal u hu.2)
    obtain ⟨b,mem,rfl⟩ := List.mem_map.mp index
    obtain ⟨k,rfl⟩ := List.mem_ofFn.mp mem
    obtain ⟨j,h⟩ := idx k.val
    exact read_bit j (by decide) fun u hu => h u hu.2
  obtain ⟨b,_,rfl⟩ := List.mem_map.mp body
  exact constant_bit false fun u hu => (hu.1.1.2 (reveal u hu.2)).elim

@[expose] public def AtControl (past : A → Option Bits) (r : Round) (t : Nat) (u : A) :=
  (past u).isSome = true ∧ Source.control r ((past u).getD []) = t

@[expose] public def ServerColumns (q : Resources) (src : A → Bits)
    (past : A → Option Bits) (r : Round) (m : A → Oracle.Move) :=
  ∀ f ∈ controls q m, BitsTest.Reads src f.value 1 (fun u => f.check u ∧ AtControl past r 5 u)

public theorem select_columns (frame : FrameWires src past r)
    (off : ∀ u, (past u).isSome = false → (m u).tag = 7)
    (skip : ∀ t, t ≠ 5 → t ≠ 6 → ∀ u, AtControl past r t u → (m u).tag = 7)
    (disclose : ∀ u, AtControl past r 6 u → (m u).tag = 6 ∧
      (m u).index = Source.index r ((past u).getD []))
    (serve : ServerColumns q src past r m) :
    Simple src (controls q m) 5 := by
  intro f hf
  refine four_reads (depth := 1) frame.1 frame.2.1 (idle_columns off hf) ?_
  intro t
  by_cases server : t = 5
  · subst t
    exact serve f hf
  by_cases reveal : t = 6
  · subst t
    refine reveal_columns (check := AtControl past r 6)
      (fun u hu => (disclose u hu).1) ?_ hf
    intro k
    obtain ⟨j,h⟩ := frame.2.2 k
    refine ⟨j,fun u hu => ?_⟩
    rw [(disclose u hu).2]
    exact h u hu.1
  exact idle_columns (skip t server reveal) hf

end TlsAuthentication.Foundations.Signatures.Order.Observed
