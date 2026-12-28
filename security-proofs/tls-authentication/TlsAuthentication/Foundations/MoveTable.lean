module

public import TlsAuthentication.Foundations.MoveRead
public import TlsAuthentication.Foundations.ReplaySparse

/-!
# Finite selection of bounded oracle answers

Only the public input determines the selected answer. A predicate on
the underlying sample can further restrict the required rows. Neither
the predicate nor the sample is passed to the oracle player.
-/

namespace TlsAuthentication.Foundations.Oracle.Packed
open Targets Circuit Composition Authority

variable {Ω : Type} (law : Law Ω) (input : Ω → Bits) (P : Ω → Prop)

/-- Count a required input only once, irrespective of how many
weighted atoms request it. -/
@[expose] public noncomputable def keys : List Bits :=
  ReplayTable.rowKeys law input (fun ω _ => P ω)

public theorem mem_keys {k : Bits} :
    k ∈ keys law input P ↔ ∃ ω, law.support ω ∧ input ω = k ∧ P ω := by
  rw [keys,ReplayTable.mem_rowKeys]
  exact ⟨fun ⟨ω,hw,eq,_,p⟩ => ⟨ω,hw,eq,p⟩, fun ⟨ω,hw,eq,p⟩ => ⟨ω,hw,eq,[],p⟩⟩

@[expose] public def price (width out count : Nat) : Nat :=
  Lookup.projectBudget width (min width (count-1)) out count

public theorem price_mono {w n a b : Nat} (h : a ≤ b) : price w n a ≤ price w n b :=
  Lookup.projectBudget_mono (by omega) h

/-- The selected output need only be constant on classes indistinguishable
by zero-extended wire reads on the support of the request. -/
public theorem pack (width n : Nat) (out : Ω → Bytes)
    (fits : ∀ ω, law.support ω → (input ω).length ≤ width)
    (bound : ∀ ω, law.support ω → P ω → (out ω).length ≤ n)
    (stable : ∀ u v, law.support u → law.support v →
      (∀ j, wire (input u) j = wire (input v) j) → P u → P v → out u = out v) :
    ∃ r : Extract.Replay, r.size ≤ price width n (keys law input P).length ∧
      ∀ ω, law.support ω → P ω → out ω <+: r.bytes (input ω) := by
  let R := fun ω x => P ω ∧ x = out ω
  have len : ReplayTable.rowCount law input R ≤ (keys law input P).length := by
    exact ReplayTable.rowCount_le_cover _ _ _ _ (fun ω hw _ h =>
      (mem_keys _ _ _).mpr ⟨ω,hw,rfl,h.1⟩)
  obtain ⟨r,size,ok⟩ := ReplayTable.sparse_replay_min law input R width n fits
    (fun ω hw x h => h.2.symm ▸ bound ω hw h.1)
    (fun u v hu hv eq _ _ x y => x.2.trans ((stable u v hu hv eq x.1 y.1).trans y.2.symm))
  exact ⟨r,Nat.le_trans size (price_mono len),fun ω hw p => ok ω hw _ ⟨p,rfl⟩⟩

/-- Both round descriptions are billed in full, including repeated gates. -/
@[expose] public def work (width indexWidth left right count : Nat) : Nat :=
  (price width (indexWidth + 3 + left) count + (natBits (8*indexWidth)).length + 25) +
    (price width (0 + 3 + right) count + (natBits (8*0)).length + 25)

public theorem work_mono {w k l r m n : Nat} (h : m ≤ n) :
    work w k l r m ≤ work w k l r n :=
  Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add_right (price_mono h) _) _)
    (Nat.add_le_add_right (Nat.add_le_add_right (price_mono h) _) _)

@[expose] public def Fits (k l r : Nat) (m : Move) : Prop :=
  m.tag < 8 ∧ m.index < UInt8.size^k ∧ m.left.length < 2^16 ∧ m.right.length < 2^16 ∧
    m.left.length ≤ l ∧ m.right.length ≤ r

public theorem select (width k l r : Nat) (out : Ω → Move)
    (fits : ∀ ω, law.support ω → (input ω).length ≤ width)
    (bound : ∀ ω, law.support ω → P ω → Fits k l r (out ω))
    (stable : ∀ u v, law.support u → law.support v →
      (∀ j, wire (input u) j = wire (input v) j) → P u → P v → out u = out v) :
    ∃ p : Player, Eligible ⟨work width k l r (keys law input P).length,0,0⟩ p ∧
      ∀ ω, law.support ω → P ω →
        ∀ (X : Type) (step : X → Move → X × Bits) (s : X),
          Oracle.run p (input ω) step s = (s,out ω) := by
  obtain ⟨x,px,hx⟩ := pack law input P width (k+3+l)
    (fun ω => encode k (out ω).tag (out ω).index (out ω).left) fits
    (fun ω hw yes => by rw [encode_length]; exact Nat.add_le_add_left (bound ω hw yes).2.2.2.2.1 _)
    (fun u v hu hv eq pu pv => by rw [stable u v hu hv eq pu pv])
  obtain ⟨y,py,hy⟩ := pack law input P width (0+3+r)
    (fun ω => encode 0 0 0 (out ω).right) fits
    (fun ω hw yes => by rw [encode_length]; exact Nat.add_le_add_left (bound ω hw yes).2.2.2.2.2 _)
    (fun u v hu hv eq pu pv => by rw [stable u v hu hv eq pu pv])
  refine ⟨player k x y,⟨Nat.zero_le _,?_⟩,?_⟩
  · change 0 + ((round k x).size + (round 0 y).size) ≤ _
    rw [Nat.zero_add]
    exact Nat.add_le_add
      (Nat.le_trans (round_size_prefix k x) (Nat.add_le_add_right (Nat.add_le_add_right px _) _))
      (Nat.le_trans (round_size_prefix 0 y) (Nat.add_le_add_right (Nat.add_le_add_right py _) _))
  · intro ω hw yes X step s
    obtain ⟨tag,index,left,right,_⟩ := bound ω hw yes
    exact run k x y _ step s _ tag index left right (hx ω hw yes) (hy ω hw yes)

end TlsAuthentication.Foundations.Oracle.Packed
