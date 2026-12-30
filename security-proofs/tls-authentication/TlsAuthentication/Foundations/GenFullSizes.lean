module

public import TlsAuthentication.Foundations.GenExecRoute
public import TlsAuthentication.Foundations.GenExecHello
import all TlsAuthentication.Foundations.DrawSourceHello
import all TlsAuthentication.Foundations.Framing
import all TlsAuthentication.Foundations.HelloDemand
import all TlsAuthentication.Targets.Client
import all TlsAuthentication.Handshake
import all tls.ClientComp
import all tls.Messages.ClientHello
import all tls.Wire
import all tls.Wire.Presentation

/-!
# Draw limits from a successful ClientHello encoding

The outer extension vector contains both supported_groups and key_share.
Its 16-bit length bounds the combined sizes of those vectors, counting
duplicates. The real share generator fixes each entry's encoded length.
The full schedule includes the largest possible retry for this configuration.
No assumption about the meter, plaintext record size or deployment is used.
-/

namespace TlsAuthentication.Foundations.Generator.Machine
open Targets Composition Experiment Spec.TlsConn Spec.TlsClient Recorder.Progress
open Spec.Tlsext Spec.Tlsext.Presentation

variable {cfg : Config} {t tail : Trace} {b : Wire} {h : Hello}
  {addr : Vector UInt8 4} {x : Sample} {view : Observation}
  {last : Spec.TlsConn.State} {w : Flight}

private theorem vectors_fit {random : Random} {sid : Bytes} {shares : List KeyShareEntry}
    {offer : ClientHello} {bs : Bytes}
    (made : makeOffer cfg random sid shares none = some (offer,bs)) :
    (shares.flatMap Codec.encode).length + 2 * cfg.groups.length ≤ 65535 := by
  unfold makeOffer at made
  obtain ⟨groups,hg,h⟩ := Option.bind_eq_some_iff.mp made
  iterate 2 obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨entries,hk,h⟩ := Option.bind_eq_some_iff.mp h
  iterate 4 obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨g,eg,h⟩ := Option.bind_eq_some_iff.mp h
  iterate 3 obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨k,ek,h⟩ := Option.bind_eq_some_iff.mp h
  iterate 4 obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨ext,he,_⟩ := Option.bind_eq_some_iff.mp h
  have group : (Codec.encode g).length = 4 + (Codec.encode groups).length :=
    Framing.ext_len eg
  have keys : (Codec.encode k).length = 4 + (Codec.encode entries).length :=
    Framing.ext_len ek
  have room := ext.le_ceiling
  rw [Framing.items_of he] at room
  simp only [List.flatMap_append,List.flatMap_cons,List.flatMap_nil,List.length_append,
    group,keys,Framing.size_vec16 hg,Framing.vec_len entries,Framing.items_of hk] at room
  omega

private theorem entries_fit {out : Bytes}
    (built : Runs (buildClientHello cfg) t (h,out) tail) :
    (cfg.keyShareGroups.map entrySize).sum + 2 * cfg.groups.length ≤ 65535 := by
  unfold buildClientHello at built
  obtain ⟨_,_,_,built⟩ := Runs.bind_iff.mp built
  obtain ⟨_,_,_,built⟩ := Runs.bind_iff.mp built
  obtain ⟨keys,_,shares,built⟩ := Runs.bind_iff.mp built
  obtain ⟨_,_,_,built⟩ := Runs.bind_iff.mp built
  obtain ⟨⟨_,_⟩,_,made,_⟩ := Runs.bind_iff.mp built
  have room := vectors_fit (Framing.succeeds made)
  have size := Framing.shares_len cfg.keyShareGroups [] shares
  simp only [List.reverse_nil,List.map_nil,List.flatMap_nil,List.length_nil,Nat.zero_add] at size
  rwa [size] at room

/-- Count requests and bytes separately. A fresh share can add at most
two requests for at most 96 bytes, independent of the original list. -/
public theorem built_sizes {out : Bytes} (built : Runs (buildClientHello cfg) t (h,out) tail) :
    (requests cfg ++ retrySchedule cfg).length ≤ 1728 ∧
    Recorder.DrawSource.size (requests cfg ++ retrySchedule cfg) ≤ 55328 := by
  have room := entries_fit built
  have groups := cfg.keyShareGroups_sublist.2.length_le
  obtain ⟨_,_,count,units,total,price⟩ := Recorder.DrawSource.shares cfg.keyShareGroups
  obtain ⟨_,more,extra⟩ := Recorder.DrawSource.extra_size (retry_extra cfg)
  rw [List.length_append,Recorder.DrawSource.size_append]
  rw [show Recorder.DrawSource.size (requests cfg) =
    32 + (32 + Recorder.DrawSource.size (cfg.keyShareGroups.flatMap shareRequests)) by rfl]
  simp only [requests,List.length_cons]
  omega

public theorem full_sizes
    (cap : Captured (Recorder.instrument Recorder.actual) addr x view last t b w) :
    (requests x.config ++ retrySchedule x.config).length ≤ 1728 ∧
    Recorder.DrawSource.size (requests x.config ++ retrySchedule x.config) ≤ 55328 := by
  obtain ⟨_,_,_,_,_,_,_,_,_,_,⟨_,neg⟩,_⟩ := cap.2.2.2.2.2.2.1
  obtain ⟨_,_,⟨_,_,built,_⟩,_⟩ := neg
  exact built_sizes built

public theorem full_length
    (cap : Captured (Recorder.instrument Recorder.actual) addr x view last t b w) :
    (requests x.config ++ retrySchedule x.config).length ≤ 2048 :=
  Nat.le_trans (full_sizes cap).1 (by decide)

public theorem full_charge
    (cap : Captured (Recorder.instrument Recorder.actual) addr x view last t b w) :
    let rs := requests x.config ++ retrySchedule x.config
    rs.length + Recorder.DrawSource.size rs ≤ 57056 :=
  Nat.add_le_add (full_sizes cap).1 (full_sizes cap).2

private theorem private_share {g : NamedGroup} {req : Request}
    (mem : req ∈ shareRequests g) :
    req.1 = .privateDrbg ∧ (req.2 = 32 ∨ req.2 = 64) := by
  unfold shareRequests at mem
  split at mem <;> simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
  · rcases mem with rfl | rfl <;> simp
  · subst req
    simp

public theorem full_tail (cfg : Config) (req : Request)
    (mem : req ∈ (requests cfg ++ retrySchedule cfg).drop 2) :
    req.1 = .privateDrbg ∧ (req.2 = 32 ∨ req.2 = 64) := by
  change req ∈ cfg.keyShareGroups.flatMap shareRequests ++ retrySchedule cfg at mem
  rcases List.mem_append.mp mem with initial | extra
  · obtain ⟨g,_,share⟩ := List.mem_flatMap.mp initial
    exact private_share share
  unfold retrySchedule at extra
  cases eq : retryGroup cfg with
  | none => simp [eq] at extra
  | some g => exact private_share (g := g) (by simpa only [eq,Option.map_some,
      Option.getD_some] using extra)

public theorem full_private (cfg : Config) (req : Request)
    (mem : req ∈ (requests cfg ++ retrySchedule cfg).drop 2) :
    req.1 = .privateDrbg := (full_tail cfg req mem).1

public theorem full_width (cfg : Config) (req : Request)
    (mem : req ∈ requests cfg ++ retrySchedule cfg) :
    0 < req.2 ∧ req.2 < 2^16 := by
  change req ∈ (.publicDrbg,32) :: (.publicDrbg,32) ::
    (cfg.keyShareGroups.flatMap shareRequests ++ retrySchedule cfg) at mem
  rcases List.mem_cons.mp mem with rfl | mem
  · decide
  rcases List.mem_cons.mp mem with rfl | mem
  · decide
  have sizes := (full_tail cfg req mem).2
  omega

end TlsAuthentication.Foundations.Generator.Machine
