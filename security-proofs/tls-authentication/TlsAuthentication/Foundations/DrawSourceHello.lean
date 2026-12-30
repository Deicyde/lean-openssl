module

public import TlsAuthentication.Foundations.DrawSourceCertificate
public import TlsAuthentication.Foundations.HelloDemand
import all TlsAuthentication.Foundations.HelloDemand
import all TlsAuthentication.Targets.Client
import all MlKem
import all tls.Messages.Extensions
import all tls.Records.Protection
import all tls.Wire.Presentation

/-! # Counting hello requests with the encoded share lengths

Each offered share costs two bytes in supported_groups in addition to
its key_share entry. Even with repeated groups, a framed initial message
therefore allows at most 427 private requests. A retry adds at most two.
-/

namespace TlsAuthentication.Targets.Recorder.DrawSource
open Foundations Spec.TlsConn Spec.Tlsext Spec.Tlsext.Presentation Progress

@[expose] public def Extra (qs : List Request) :=
  qs = [] ∨ qs = [(.privateDrbg,32)] ∨ qs = [(.privateDrbg,64),(.privateDrbg,32)]

@[expose] public def size (qs : List Request) := (qs.map Prod.snd).sum

@[expose] public def Valid (qs : List Request) := ∀ q ∈ qs, q.2 ∈ widths q.1

public theorem Valid.append {xs ys : List Request} (a : Valid xs) (b : Valid ys) :
    Valid (xs ++ ys) := fun q m => (List.mem_append.mp m).elim (a q) (b q)

public theorem size_append (xs ys : List Request) : size (xs ++ ys) = size xs + size ys := by
  rw [size,List.map_append,List.sum_append]
  rfl

private theorem share (g : NamedGroup) : Extra (shareRequests g) := by
  unfold shareRequests
  split
  · exact .inr (.inr rfl)
  · exact .inr (.inl rfl)

private theorem retry (cfg : Config) (h : Hello) (r : ServerHello) :
    Extra (retryRequests cfg h r) := by
  unfold retryRequests
  split
  · exact .inl rfl
  · rename_i bytes _
    cases Codec.decodeExact (α := NamedGroup) bytes with
    | none => exact .inl rfl
    | some g => exact share g

private theorem extra_size {xs : List Request} (h : Extra xs) :
    Valid xs ∧ xs.length ≤ 2 ∧ size xs ≤ 96 := by
  rcases h with rfl | rfl | rfl <;> simp [Valid,widths,size]

private theorem shares (gs : List NamedGroup) :
    let xs := gs.flatMap shareRequests
    Valid xs ∧ gs.length ≤ xs.length ∧
    38 * xs.length ≤ (gs.map entrySize).sum + 2 * gs.length ∧
    ∃ units, size xs = 32 * units ∧ 38 * units ≤ (gs.map entrySize).sum + 2 * gs.length := by
  dsimp only
  induction gs with
  | nil => exact ⟨by simp [Valid],Nat.le_refl _,Nat.le_refl _,0,rfl,Nat.le_refl _⟩
  | cons g gs ih =>
    rw [List.flatMap_cons]
    have one : 1 ≤ (shareRequests g).length ∧ 38 * (shareRequests g).length ≤ entrySize g + 2 ∧
        ∃ units, size (shareRequests g) = 32 * units ∧ 38 * units ≤ entrySize g + 2 := by
      simp only [entrySize,shareRequests,beq_iff_eq]
      split
      · exact ⟨by decide,by decide +kernel,3,rfl,by decide +kernel⟩
      · exact ⟨by decide,by decide,1,rfl,by decide⟩
    obtain ⟨_,_,u,_,_⟩ := one
    obtain ⟨valid,_,_,v,_,_⟩ := ih
    refine ⟨(extra_size (share g)).1.append valid,?_⟩
    rw [List.length_append,List.length_cons,List.map_cons,List.sum_cons,size_append]
    exact ⟨by omega,by omega,u+v,by omega,by omega⟩

public theorem hello_valid (cfg : Config) {extra : List Request} (ok : Extra extra) :
    Valid (requests cfg ++ extra) := by
  refine Valid.append ?_ (extra_size ok).1
  intro q mem
  rcases List.mem_cons.mp mem with rfl | mem
  · decide
  rcases List.mem_cons.mp mem with rfl | mem
  · decide
  exact (shares cfg.keyShareGroups).1 q mem

public theorem hello_limit {cfg : Config} {extra : List Request} (ok : Extra extra)
    (frame : firstHelloSize cfg ≤ Spec.Tlsrecord.maxPlaintextLength) :
    3 ≤ (requests cfg).length ∧ (requests cfg).length ≤ 429 ∧
    (requests cfg ++ extra).length ≤ 431 ∧ size (requests cfg ++ extra) ≤ 13824 := by
  have len := cfg.keyShareGroups_sublist.2.length_le
  have pos := List.length_pos_iff.mpr cfg.keyShareGroups_sublist.1
  obtain ⟨_,_,_,_,_⟩ := (shares cfg.keyShareGroups).2
  have right := (extra_size ok).2
  unfold firstHelloSize Spec.Tlsrecord.maxPlaintextLength at frame
  rw [List.length_append,size_append]
  rw [show size (requests cfg) = 32 + (32 + size (cfg.keyShareGroups.flatMap shareRequests)) by rfl]
  simp only [requests,List.length_cons]
  omega

private theorem reply_block (xs : List Reply) (u : Trace) :
    asks (xs.map event ++ u) = xs.map Prod.fst ++ asks u := by
  simp only [asks,replies_append,replies_event,List.map_append]

public theorem hello {b : Wire} {cfg : Config} {t u : Trace} {h : Hello}
    (built : b.Hellos cfg t h u) :
    ∃ extra, Extra extra ∧ asks t = requests cfg ++ extra ++ asks u := by
  obtain ⟨first,tail,run,again⟩ := built
  obtain ⟨xs,cut,eq⟩ := first_requests run
  rw [cut,reply_block,eq]
  cases choice : b.retry with
  | none =>
    rw [choice] at again
    obtain ⟨rfl,_,_⟩ := again
    exact ⟨[],.inl rfl,by rw [List.append_nil]; rfl⟩
  | some pair =>
    obtain ⟨hrr,next⟩ := pair
    rw [choice] at again
    obtain ⟨r,rest,rfl,_,rerun⟩ := again
    obtain ⟨ys,cut',eq'⟩ := second_requests rerun
    refine ⟨_,retry cfg first r,?_⟩
    change requests cfg ++ asks rest = _
    rw [cut',reply_block,eq',List.append_assoc]
    rfl

end TlsAuthentication.Targets.Recorder.DrawSource
