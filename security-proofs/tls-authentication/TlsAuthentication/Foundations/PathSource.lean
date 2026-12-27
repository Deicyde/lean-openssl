module

public import TlsAuthentication.Foundations.PathSourceBytes
public import CertChain
import all PathBuilding

/-!
# Sources of every certificate selected by path building

Follow the same stateful issuer search as `Spec.CertChain.buildPath_eq_some`.
Both the trusted-store pass and the optional self-issued filter over sent
copies retain the original certificate. The proof uses no name comparison,
uniqueness or encoding assumptions.
-/

namespace TlsAuthentication.Foundations.Authority
open Spec.CertChain
open Spec.X509 (Certificate)

private theorem state_bind (action : StateM σ α) (next : α → StateM σ β) (state : σ) :
    ((action >>= next).run state) = (next (action.run state).1).run (action.run state).2 := rfl

private theorem chosen {now : Spec.Calendar.DateTime} {eligible : Certificate → Bool}
    {entries : List (Copy × Certificate)} {best : Option Certificate}
    {keys : List Copy} {d : Certificate} (P : Certificate → Prop)
    (sources : ∀ entry ∈ entries, P entry.2) (start : ∀ c ∈ best, P c)
    (ok : ((bestIssuer now eligible entries best).run keys).1 = some d) : P d := by
  induction entries generalizing best keys with
  | nil => exact start d ok
  | cons pair tail ih =>
    obtain ⟨copy,c⟩ := pair
    have head : P c := sources _ List.mem_cons_self
    have rest := fun entry mem => sources entry (List.mem_cons_of_mem _ mem)
    simp only [bestIssuer,state_bind] at ok
    split at ok
    · exact ih rest start ok
    split at ok
    · cases ok; exact head
    · refine ih rest ?_ ok
      split
      · simpa using head
      · exact start

private theorem from_sent {sent : List Certificate}
    {test : Copy × Certificate → Bool} {guard : Bool}
    (e : Copy × Certificate)
    (member : e ∈ (if guard then
        (sent.zipIdx.map fun (d,i) => (Copy.sent i,d)).filter test
      else sent.zipIdx.map fun (d,i) => (Copy.sent i,d))) :
    e.2 ∈ sent := by
  have mem : e ∈ sent.zipIdx.map (fun (d,i) => (Copy.sent i,d)) := by
    split at member
    · exact (List.mem_filter.mp member).1
    · exact member
  obtain ⟨⟨d,i⟩,inside,rfl⟩ := List.mem_map.mp mem
  exact List.mem_of_getElem? (List.mem_zipIdx_iff_getElem?.mp inside)

private theorem extend_sources {now : Spec.Calendar.DateTime} {anchors sent : List Certificate}
    {fuel : Nat} {partialPath : List Certificate} {trusted : Bool} {keys : List Copy}
    {path : List Certificate} (P : Certificate → Prop)
    (trust : ∀ c ∈ anchors, P c) (peer : ∀ c ∈ sent, P c)
    (initial : ∀ c ∈ partialPath, P c)
    (ok : ((extend now anchors sent fuel partialPath trusted).run keys).1 = some path) :
    ∀ c ∈ path, P c := by
  induction fuel generalizing partialPath trusted keys with
  | zero => simp [extend] at ok
  | succ fuel ih =>
    cases partialPath with
    | nil => simp [extend] at ok
    | cons top below =>
      have cons {d} (good : P d) : ∀ c ∈ d :: top :: below, P c := by
        intro c mem
        exact (List.mem_cons.mp mem).elim (fun same => same.symm ▸ good) (initial c)
      simp only [extend] at ok
      split at ok
      · cases ok
      simp only [state_bind] at ok
      split at ok
      · rename_i a found
        have source : P a := by
          refine chosen P ?_ (by simp) found
          intro e mem
          obtain ⟨d,hd,rfl⟩ := List.mem_map.mp mem
          exact trust d (List.mem_filter.mp hd).1
        split at ok
        · split at ok
          · cases ok; exact initial
          · cases ok
        split at ok
        · cases ok; exact cons source
        · exact ih (cons source) ok
      · split at ok
        · cases ok
        simp only [state_bind] at ok
        split at ok
        · rename_i d found
          have source : P d := by
            refine chosen P ?_ (by simp) found
            intro e mem
            exact peer _ (from_sent e mem)
          exact ih (cons source) ok
        · cases ok

/-- Each path element is supplied either by the trust store or by the
peer's exact certificate list. This includes the leaf and all intermediates. -/
public theorem path_source {now : Spec.Calendar.DateTime} {anchors sent : List Certificate}
    {leaf : Certificate} {chain : List Certificate}
    (h : buildPath now anchors sent leaf = some chain) :
    ∀ c ∈ chain, c ∈ anchors ∨ c ∈ leaf :: sent := by
  change (Option.map List.reverse ((extend now anchors sent (maxDepth + 2) [leaf] false).run
    ((recordRead .endEntity leaf).run []).2).1) = some chain at h
  obtain ⟨path,ok,rfl⟩ := Option.map_eq_some_iff.mp h
  intro c mem
  exact extend_sources (fun x => x ∈ anchors ∨ x ∈ leaf :: sent)
    (fun _ m => .inl m) (fun _ m => .inr (List.mem_cons_of_mem _ m))
    (by simp) ok c (List.mem_reverse.mp mem)

end TlsAuthentication.Foundations.Authority
