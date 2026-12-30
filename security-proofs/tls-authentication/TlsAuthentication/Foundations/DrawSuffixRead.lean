module

public import TlsAuthentication.Foundations.DrawSuffixRequest
public import TlsAuthentication.Foundations.DrawSuffixScan
import all TlsAuthentication.Foundations.GeneratorMatchWire

/-!
# Reading a marked 32-byte reply at an unknown offset

A coarse scan retains one 783-bit slice for every 512 possible offsets.
A second scan on the winning slice resolves the exact bit displacement.
Both scans run once, irrespective of which later test consumes the reply.
-/

namespace TlsAuthentication.Foundations.Generator.Suffix
open Targets Circuit Authority.Lookup

@[expose] public def blocks (cap : Nat) := cap / 512 + 1
@[expose] public def outer (skip cap i : Nat) := skip + min i (cap+2048) + 2
@[expose] public def inner (i : Nat) := 4 * min i 783
@[expose] public def coarse (skip cap : Nat) := scan (outer skip cap) 512 783 (blocks cap)
@[expose] public def fine := scan inner 1 270 512
@[expose] public def locate (skip cap : Nat) : Code := coarse skip cap ++ fine

@[expose] public def count (cap : Nat) := blocks cap * 4671 + 512 * 1086

public theorem locate_length (skip cap : Nat) : (locate skip cap).length = count cap := by
  rw [locate,coarse,fine,List.length_append,scan_length,scan_length]
  rfl

public theorem locate_uses (skip cap : Nat) : Uses (locate skip cap) (count cap + cap + skip + 8192) := by
  have large := scan_uses (src := outer skip cap) (cap := skip + (cap+2048) + 2)
    (fun i => by unfold outer; have := Nat.min_le_right i (cap+2048); omega) 512 783 (blocks cap)
  have small := scan_uses (src := inner) (cap := 4*783)
    (fun i => Nat.mul_le_mul_left 4 (Nat.min_le_right i _)) 1 270 512
  unfold perBlock at large small
  unfold count
  exact (large.weaken (by omega)).append (small.weaken (by omega))

variable {aux : Bits} {bs : Bytes} {cap : Nat}

private theorem ending (len : bs.length = 32) (aux : Bits) :
    wire (frame aux bs) (aux.length + 271) = true ∧
      ∀ j, aux.length + 271 < j → wire (frame aux bs) j = false := by
  let pre := aux ++ true :: octets bs
  have pl : pre.length = aux.length + 270 := by
    unfold pre
    rw [List.length_append,List.length_cons,Match.length32 bs len]
  have tail (j : Nat) (hj : aux.length + 270 ≤ j) :
      wire (frame aux bs) j = wire marker (j - (aux.length + 270)) := by
    change wire (pre ++ marker) j = _
    rw [wire,List.getElem?_append_right (by omega),pl]; rfl
  refine ⟨?_,?_⟩
  · rw [tail _ (by omega),show aux.length + 271 - (aux.length + 270) = 1 by omega]
    rfl
  · intro j hj
    rw [tail _ (by omega)]
    generalize h : j - (aux.length + 270) = i
    have two : 2 ≤ i := by omega
    obtain ⟨x,rfl⟩ := Nat.exists_eq_add_of_le two
    cases x with
    | zero => rfl
    | succ x =>
      cases x with
      | zero => rfl
      | succ x => rw [wire,List.getElem?_eq_none (by change 4 ≤ _; omega)]; rfl

private theorem coarse_read (front : Bits) (size : aux.length ≤ cap) (len : bs.length = 32)
    (j : Nat) (lt : j < 783) :
    wire (gates (front ++ frame aux bs) (coarse front.length cap)) (4*j) =
      wire (frame aux bs) (aux.length / 512 * 512 + j) := by
  let xs := false :: true :: (front ++ frame aux bs)
  have read (i : Nat) (hi : i ≤ cap + 1600) :
      wire xs (outer front.length cap i) = wire (frame aux bs) i := by
    rw [outer,Nat.min_eq_left (by omega)]
    change wire (front ++ frame aux bs) (front.length + i) = _
    rw [wire,List.getElem?_append_right (by omega),Nat.add_sub_cancel_left]; rfl
  obtain ⟨one,zero⟩ := ending len aux
  have on : Marked xs (outer front.length cap) 512 (aux.length / 512) := by
    refine ⟨aux.length % 512,by omega,?_⟩
    rw [read _ (by omega),show aux.length / 512 * 512 + (271 + aux.length % 512)
      = aux.length+271 by omega]
    exact one
  have off : ∀ i, aux.length / 512 < i → i < blocks cap → ¬ Marked xs (outer front.length cap) 512 i := by
    unfold blocks
    rintro i larger hi ⟨k,hk,yes⟩
    rw [read _ (by omega),zero _ (by omega)] at yes
    contradiction
  have e := last_mark on off (by unfold blocks; omega) lt
  exact e.trans (read _ (by omega))

public theorem locate_read (front : Bits) (size : aux.length ≤ cap) (len : bs.length = 32)
    (j : Nat) (lt : j < 270) :
    wire (gates (front ++ frame aux bs) (locate front.length cap)) (4*j) = wire (true :: octets bs) j := by
  let ys := gates (front ++ frame aux bs) (coarse front.length cap)
  have read (i : Nat) (hi : i < 783) :
      wire ys (inner i) = wire (frame aux bs) (aux.length / 512 * 512 + i) := by
    rw [inner,Nat.min_eq_left (by omega)]
    exact coarse_read front size len i hi
  obtain ⟨one,zero⟩ := ending len aux
  have on : Marked ys inner 1 (aux.length % 512) := by
    refine ⟨0,by decide,?_⟩
    rw [read _ (by omega),show aux.length / 512 * 512 + (aux.length % 512 * 1 + (271+0))
      = aux.length+271 by omega]
    exact one
  have off : ∀ i, aux.length % 512 < i → i < 512 → ¬ Marked ys inner 1 i := by
    rintro i larger hi ⟨k,hk,yes⟩
    rw [read _ (by omega),zero _ (by omega)] at yes
    contradiction
  have e := last_mark on off (by omega) lt
  rw [read _ (by omega),show aux.length / 512 * 512 + (aux.length % 512 * 1 + j)
    = aux.length+j by omega] at e
  change wire (run (false :: true :: (front ++ frame aux bs)) (coarse front.length cap ++ fine)) _ = _
  rw [run_append]
  refine e.trans ?_
  have h : (true :: octets bs).length = 270 := by rw [List.length_cons,Match.length32 _ len]
  rw [frame,List.append_assoc,wire,List.getElem?_append_right (by omega),Nat.add_sub_cancel_left,
    List.getElem?_append_left (by omega)]
  rfl

end TlsAuthentication.Foundations.Generator.Suffix
