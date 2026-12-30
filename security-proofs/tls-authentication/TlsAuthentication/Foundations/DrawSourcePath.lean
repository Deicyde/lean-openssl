module

public import CertChain
import all PathBuilding

/-! # One public request per certificate copy at most

The issuer search can revisit a candidate on different passes. Its state
records each read that needs a key just once. Sent certificates are
indexed by position, so duplicated wire encodings are allowed.
-/

namespace TlsAuthentication.Targets.Recorder.DrawSource
open Spec.CertChain
open Spec.X509 (Certificate)

private theorem state_bind (action : StateM σ α) (next : α → StateM σ β) (state : σ) :
    ((action >>= next).run state) = (next (action.run state).1).run (action.run state).2 := rfl

private def Bounded (copies keys : List Copy) := keys.Nodup ∧ keys ⊆ copies

private theorem read {copies keys : List Copy} {copy : Copy} {c : Certificate}
    (pre : Bounded copies keys) (mem : copy ∈ copies) :
    Bounded copies ((recordRead copy c).run keys).2 := by
  change Bounded copies (if !keys.contains copy && drawsOnRead c then copy :: keys else keys)
  split
  · rename_i add
    simp only [Bool.and_eq_true,Bool.not_eq_true'] at add
    have fresh : copy ∉ keys := fun m => Bool.eq_false_iff.mp add.1 (List.contains_iff_mem.mpr m)
    exact ⟨List.nodup_cons.mpr ⟨fresh,pre.1⟩,List.cons_subset.mpr ⟨mem,pre.2⟩⟩
  exact pre

private theorem best {now : Spec.Calendar.DateTime} {eligible : Certificate → Bool}
    {entries : List (Copy × Certificate)} {current : Option Certificate}
    {copies keys : List Copy} (pre : Bounded copies keys)
    (source : ∀ e ∈ entries, e.1 ∈ copies) :
    Bounded copies ((bestIssuer now eligible entries current).run keys).2 := by
  induction entries generalizing current keys with
  | nil => rw [bestIssuer]; exact pre
  | cons pair tail ih =>
    obtain ⟨copy,c⟩ := pair
    have head := read (c := c) pre (source _ List.mem_cons_self)
    have rest := fun entry mem => source entry (List.mem_cons_of_mem _ mem)
    simp only [bestIssuer,state_bind]
    split
    · exact ih head rest
    split
    · exact head
    exact ih head rest

private def copies (anchors sent : List Certificate) :=
  Copy.endEntity :: (anchors.map Copy.anchor ++ (List.range sent.length).map Copy.sent)

private theorem from_store {anchors sent : List Certificate} {test : Certificate → Bool}
    (e : Copy × Certificate)
    (mem : e ∈ (anchors.filter test).map (fun a => (Copy.anchor a,a))) :
    e.1 ∈ copies anchors sent := by
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp mem
  exact List.mem_cons_of_mem _ (List.mem_append_left _
    (List.mem_map.mpr ⟨d,(List.mem_filter.mp hd).1,rfl⟩))

private theorem from_sent {anchors sent : List Certificate} {test : Copy × Certificate → Bool}
    {guard : Bool} (e : Copy × Certificate)
    (member : e ∈ (if guard then
        (sent.zipIdx.map fun (d,i) => (Copy.sent i,d)).filter test
      else sent.zipIdx.map fun (d,i) => (Copy.sent i,d))) :
    e.1 ∈ copies anchors sent := by
  have mem : e ∈ sent.zipIdx.map (fun (d,i) => (Copy.sent i,d)) := by
    split at member
    · exact (List.mem_filter.mp member).1
    · exact member
  obtain ⟨⟨d,i⟩,inside,rfl⟩ := List.mem_map.mp mem
  have index : i < sent.length := List.snd_lt_of_mem_zipIdx inside
  exact List.mem_cons_of_mem _ (List.mem_append_right _
    (List.mem_map.mpr ⟨i,List.mem_range.mpr index,rfl⟩))

private theorem search {now : Spec.Calendar.DateTime} {anchors sent : List Certificate}
    {fuel : Nat} {partialPath : List Certificate} {trusted : Bool} {keys : List Copy}
    (pre : Bounded (copies anchors sent) keys) :
    Bounded (copies anchors sent) ((extend now anchors sent fuel partialPath trusted).run keys).2 := by
  induction fuel generalizing partialPath trusted keys with
  | zero => rw [extend]; exact pre
  | succ fuel ih =>
    cases partialPath with
    | nil => simp only [extend]; exact pre
    | cons top below =>
      simp only [extend]
      split
      · exact pre
      simp only [state_bind]
      split
      · split
        · exact best pre from_store
        split
        · exact best pre from_store
        exact ih (best pre from_store)
      · split
        · exact best pre from_store
        simp only [state_bind]
        split
        · exact ih (best (best pre from_store) from_sent)
        exact best (best pre from_store) from_sent

public theorem public_limit (now : Spec.Calendar.DateTime) (anchors sent : List Certificate)
    (leaf : Certificate) :
    (buildPathWithDraws now anchors sent leaf).2 ≤ anchors.length + sent.length + 1 := by
  have start : Bounded (copies anchors sent) [] := ⟨List.nodup_nil,List.nil_subset _⟩
  have done := search (now := now) (fuel := maxDepth + 2) (partialPath := [leaf])
    (trusted := false) (read (copy := .endEntity) (c := leaf) start List.mem_cons_self)
  have lim := done.1.length_le_of_subset done.2
  have size : (copies anchors sent).length = anchors.length + sent.length + 1 := by simp [copies]
  rw [size] at lim
  exact lim

end TlsAuthentication.Targets.Recorder.DrawSource
