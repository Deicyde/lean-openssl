module

public import TlsAuthentication.Foundations.DrawDemand
public import TlsAuthentication.Foundations.Framing
import all tls.Messages.ClientHello
import all tls.Messages.Extensions
import all tls.ClientComp
import all tls.Records.Protection
import all tls.Records.Output
import all tls.Wire
import all tls.Wire.Presentation

/-!
# The exact requests consumed by successful ClientHello builders

The first flight uses two public draws and the configured list of shares
in order, including duplicates. A cookie-only retry reuses the shares.
A retry naming a group requests only that group's new private draws.
-/

namespace TlsAuthentication.Targets.Recorder.Progress
open Foundations Spec.TlsConn Spec.TlsClient Spec.Tlsext Spec.Tlsext.Presentation

@[expose] public def shareRequests (group : NamedGroup) : List Request :=
  if group == NamedGroup.X25519MLKEM768 then [(.privateDrbg,64),(.privateDrbg,32)]
  else [(.privateDrbg,32)]

@[expose] public def requests (cfg : Config) : List Request :=
  (.publicDrbg,32) :: (.publicDrbg,32) :: cfg.keyShareGroups.flatMap shareRequests

public def retryRequests (_cfg : Config) (_hello : Hello) (retry : ServerHello) : List Request :=
  match extensionData retry.extensions.items ExtensionType.key_share with
  | none => []
  | some bytes => ((Codec.decodeExact (α := NamedGroup) bytes).map shareRequests).getD []

variable {cfg : Config} {hello : Hello} {retry : ServerHello} {x : Hello × List UInt8}
  {t tail : Trace}

private theorem silent {α : Type} {v : Option α} {a : α}
    (h : Runs (orInternal v) t a tail) : v = some a ∧ t = tail := by
  cases v with
  | none => cases h
  | some val => cases h; exact ⟨rfl,rfl⟩

private theorem share_requests {g : NamedGroup} {key : KeyShareEntry × PrivateKey}
    (ok : Runs (keyShare g) t key tail) :
    ∃ xs : List Reply, t = xs.map event ++ tail ∧ xs.map Prod.fst = shareRequests g := by
  unfold keyShare at ok
  split at ok
  · rename_i hybrid
    obtain ⟨seed,_,drawSeed,ok⟩ := Runs.bind_iff.mp ok
    obtain ⟨_,_,d,ok⟩ := Runs.bind_iff.mp ok
    obtain ⟨_,_,z,ok⟩ := Runs.bind_iff.mp ok
    split at ok
    · cases ok
    obtain ⟨scalar,_,draw,ok⟩ := Runs.bind_iff.mp ok
    obtain ⟨_,_,a,ok⟩ := Runs.bind_iff.mp ok
    split at ok
    case' h_2 => cases ok
    obtain ⟨_,_,e,ok⟩ := Runs.bind_iff.mp ok
    obtain ⟨_,rfl⟩ := Runs.pure_iff.mp ok
    refine ⟨[((.privateDrbg,64),seed),((.privateDrbg,32),scalar)],?_,?_⟩
    · rw [Runs.perform_iff.mp drawSeed,(silent d).2,(silent z).2,Runs.perform_iff.mp draw,
        (silent a).2,(silent e).2]; rfl
    · rw [shareRequests,ite_eq_left hybrid]; rfl
  · rename_i plain
    split at ok
    case' isFalse => cases ok
    obtain ⟨scalar,_,draw,ok⟩ := Runs.bind_iff.mp ok
    obtain ⟨_,_,a,ok⟩ := Runs.bind_iff.mp ok
    obtain ⟨_,_,e,ok⟩ := Runs.bind_iff.mp ok
    obtain ⟨_,rfl⟩ := Runs.pure_iff.mp ok
    refine ⟨[((.privateDrbg,32),scalar)],?_,?_⟩
    · rw [Runs.perform_iff.mp draw,(silent a).2,(silent e).2]; rfl
    · rw [shareRequests,ite_eq_right plain]; rfl

private theorem groups_requests (groups : List NamedGroup)
    (saved : List (KeyShareEntry × PrivateKey)) {keys : List (KeyShareEntry × PrivateKey)}
    (ok : Runs (List.mapM.loop keyShare groups saved) t keys tail) :
    ∃ xs : List Reply, t = xs.map event ++ tail ∧ xs.map Prod.fst = groups.flatMap shareRequests := by
  induction groups generalizing saved t with
  | nil =>
    obtain ⟨_,rfl⟩ := Runs.pure_iff.mp ok
    exact ⟨[],rfl,rfl⟩
  | cons group groups ih =>
    obtain ⟨key,_,run,rest⟩ := Runs.bind_iff.mp ok
    obtain ⟨xs,rfl,hxs⟩ := share_requests run
    obtain ⟨ys,rfl,hys⟩ := ih (key :: saved) rest
    exact ⟨xs ++ ys,by rw [List.map_append,List.append_assoc],
      by rw [List.map_append,hxs,hys,List.flatMap_cons]⟩

public theorem first_requests (ok : Runs (buildClientHello cfg) t x tail) :
    ∃ xs : List Reply, t = xs.map event ++ tail ∧ xs.map Prod.fst = requests cfg := by
  unfold buildClientHello at ok
  obtain ⟨random,_,dr,ok⟩ := Runs.bind_iff.mp ok
  obtain ⟨sid,_,ds,ok⟩ := Runs.bind_iff.mp ok
  obtain ⟨_,_,groups,ok⟩ := Runs.bind_iff.mp ok
  obtain ⟨_,_,vec,ok⟩ := Runs.bind_iff.mp ok
  obtain ⟨⟨_,_⟩,_,made,ok⟩ := Runs.bind_iff.mp ok
  obtain ⟨_,rfl⟩ := Runs.pure_iff.mp ok
  obtain ⟨xs,events,demand⟩ := groups_requests cfg.keyShareGroups [] groups
  refine ⟨((.publicDrbg,32),random) :: ((.publicDrbg,32),sid) :: xs,?_,?_⟩
  · rw [Runs.perform_iff.mp dr,Runs.perform_iff.mp ds,events,(silent vec).2,(silent made).2]; rfl
  · rw [List.map_cons,List.map_cons,demand]; rfl

public theorem second_requests (ok : Runs (buildClientHello2 cfg hello retry) t x tail) :
    ∃ xs : List Reply, t = xs.map event ++ tail ∧ xs.map Prod.fst = retryRequests cfg hello retry := by
  unfold buildClientHello2 at ok
  dsimp only at ok
  split at ok
  · rename_i none
    obtain ⟨_,_,reuse,ok⟩ := Runs.bind_iff.mp ok
    obtain ⟨_,rfl⟩ := Runs.pure_iff.mp reuse
    obtain ⟨⟨_,_⟩,_,made,ok⟩ := Runs.bind_iff.mp ok
    obtain ⟨_,rfl⟩ := Runs.pure_iff.mp ok
    exact ⟨[],(silent made).2,by rw [retryRequests,none]; rfl⟩
  · rename_i bytes ext
    obtain ⟨group,_,decode,ok⟩ := Runs.bind_iff.mp ok
    obtain ⟨_,_,key,ok⟩ := Runs.bind_iff.mp ok
    obtain ⟨_,_,use,ok⟩ := Runs.bind_iff.mp ok
    obtain ⟨_,rfl⟩ := Runs.pure_iff.mp use
    obtain ⟨⟨_,_⟩,_,made,ok⟩ := Runs.bind_iff.mp ok
    obtain ⟨_,rfl⟩ := Runs.pure_iff.mp ok
    obtain ⟨xs,events,demand⟩ := share_requests key
    refine ⟨xs,by rw [(silent decode).2,events,(silent made).2],?_⟩
    simp only [retryRequests,ext,(silent decode).1,Option.map_some,Option.getD_some,demand]

private def Sized (qs : List Request) : Prop := ∀ q ∈ qs, 0 < q.2 ∧ q.2 < 65536

private theorem share_size (g : NamedGroup) :
    (shareRequests g).length ≤ 2 ∧ Sized (shareRequests g) := by
  unfold shareRequests
  split <;> simp [Sized]

private theorem group_size (gs : List NamedGroup) :
    (gs.flatMap shareRequests).length ≤ 2 * gs.length ∧ Sized (gs.flatMap shareRequests) := by
  induction gs with
  | nil => exact ⟨Nat.le_refl _,by simp [Sized]⟩
  | cons g gs ih =>
    rw [List.flatMap_cons]
    obtain ⟨len,sized⟩ := share_size g
    constructor
    · rw [List.length_append,List.length_cons]
      omega
    · intro q h
      exact (List.mem_append.mp h).elim (sized q) (ih.2 q)

private theorem request_size (ok : firstHelloSize cfg ≤ Spec.Tlsrecord.maxPlaintextLength) :
    (requests cfg).length ≤ 16386 ∧ Sized (requests cfg) := by
  obtain ⟨len,sized⟩ := group_size cfg.keyShareGroups
  have groups := cfg.keyShareGroups_sublist.2.length_le
  unfold firstHelloSize Spec.Tlsrecord.maxPlaintextLength at ok
  unfold requests
  constructor
  · rw [List.length_cons,List.length_cons]
    omega
  · intro q h
    rcases List.mem_cons.mp h with rfl | more
    · decide
    rcases List.mem_cons.mp more with rfl | rest
    · decide
    exact sized q rest

private theorem retry_size (cfg : Config) (hello : Hello) (retry : ServerHello) :
    (retryRequests cfg hello retry).length ≤ 2 ∧ Sized (retryRequests cfg hello retry) := by
  unfold retryRequests
  split
  · simp [Sized]
  · rename_i bytes _
    cases Codec.decodeExact (α := NamedGroup) bytes with
    | none => simp [Sized]
    | some g => exact share_size g

public theorem small_requests (ok : firstHelloSize cfg ≤ Spec.Tlsrecord.maxPlaintextLength) :
    Small (requests cfg) :=
  ⟨Nat.lt_of_le_of_lt (request_size ok).1 (by decide),(request_size ok).2⟩

public theorem small_both (ok : firstHelloSize cfg ≤ Spec.Tlsrecord.maxPlaintextLength)
    (hello : Hello) (retry : ServerHello) :
    Small (requests cfg ++ retryRequests cfg hello retry) := by
  obtain ⟨len,sized⟩ := request_size ok
  obtain ⟨len',sized'⟩ := retry_size cfg hello retry
  constructor
  · rw [List.length_append]
    omega
  · intro q h
    exact (List.mem_append.mp h).elim (sized q) (sized' q)

end TlsAuthentication.Targets.Recorder.Progress
