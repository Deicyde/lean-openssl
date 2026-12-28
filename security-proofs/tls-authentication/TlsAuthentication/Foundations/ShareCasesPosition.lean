module

public import TlsAuthentication.Foundations.ShareCasesReplay
import all TlsAuthentication.Foundations.SessionGeneralDraws
import all TlsAuthentication.Foundations.SessionGeneralKeys
import all TlsAuthentication.Foundations.Channel
import all TlsAuthentication.Foundations.CaptureWire
import all TlsAuthentication.Foundations.Framing
import all tls.Messages.ClientHello
import all tls.Messages.Session
import all tls.Messages.KeyExchange
import all tls.ClientComp
import all tls.Wire.Presentation
import all tls.Wire.PresentationTheorems

/-!
# Exact positions of initial and retry shares

Count the draws of the real key builder, even for duplicate groups.
An initial share has the sum of earlier widths as its relative offset.
A fresh retry share starts immediately after the initial key list.
-/

namespace TlsAuthentication.Foundations.Origins.ShareCases
open Targets Composition Spec.TlsConn Spec.TlsClient Spec.Tlsext Spec.Tlsext.Presentation
open Recorder Channel Generator

variable {t u : Trace} {cfg : Config} {hello : Hello} {b : Wire}

private theorem one {x : KeyShareEntry × PrivateKey} {group : NamedGroup}
    (ran : Runs (keyShare group) t x u) :
    ∃ coins, payload (events t) = coins ++ payload (events u) ∧
      coins.length = clientWidth group ∧
      clientExchange group coins = some (x.1.key_exchange.items,x.2) := by
  unfold keyShare at ran
  split at ran
  · rename_i groupEq
    obtain ⟨seed,_,drawSeed,ran⟩ := Runs.bind_iff.mp ran
    obtain ⟨d,_,getD,ran⟩ := Runs.bind_iff.mp ran
    obtain ⟨z,_,getZ,ran⟩ := Runs.bind_iff.mp ran
    split at ran
    · cases ran
    obtain ⟨scalar,tail,drawScalar,ran⟩ := Runs.bind_iff.mp ran
    obtain ⟨a,_,getA,ran⟩ := Runs.bind_iff.mp ran
    split at ran
    case' h_2 => cases ran
    rename_i share dk computed
    obtain ⟨entry,_,he,ran⟩ := Runs.bind_iff.mp ran
    obtain ⟨rfl,fin⟩ := Runs.pure_iff.mp ran
    obtain ⟨hd,rfl⟩ := internal getD
    obtain ⟨hz,rfl⟩ := internal getZ
    obtain ⟨ha,cont⟩ := internal getA
    have tailEq := cont.trans ((internal he).2.trans fin)
    obtain ⟨n,m,fd,fz,fa⟩ := hybrid hd hz ha
    have grp := eq_of_beq groupEq
    subst group
    refine ⟨seed ++ scalar,?_,?_,?_⟩
    · rw [Runs.perform_iff.mp drawSeed,Runs.perform_iff.mp drawScalar,tailEq]
      simp [events,payload,List.append_assoc]
    · rw [List.length_append,n,m]; rfl
    · change clientExchange NamedGroup.X25519MLKEM768 (seed ++ scalar) =
        some (entry.items, .x25519MlKem768 dk a)
      rw [Framing.items_of (Framing.succeeds he)]
      unfold clientExchange
      rw [ite_eq_right (by decide),ite_eq_left rfl,fd]
      simp only [Option.bind_eq_bind,Option.bind_some,fz,fa,computed]
      rfl
  · split at ran
    case' isFalse => cases ran
    rename_i groupEq
    obtain ⟨scalar,tail,draw,ran⟩ := Runs.bind_iff.mp ran
    obtain ⟨a,_,getA,ran⟩ := Runs.bind_iff.mp ran
    obtain ⟨entry,_,he,ran⟩ := Runs.bind_iff.mp ran
    obtain ⟨rfl,fin⟩ := Runs.pure_iff.mp ran
    obtain ⟨ha,cont⟩ := internal getA
    have tailEq := cont.trans ((internal he).2.trans fin)
    have grp := eq_of_beq groupEq
    subst group
    refine ⟨scalar,?_,fixed_length ha,?_⟩
    · rw [Runs.perform_iff.mp draw,tailEq]
      simp [events,payload]
    · change clientExchange NamedGroup.x25519 scalar = some (entry.items,.x25519 a)
      have fa : fixed 32 scalar = some a := ha
      rw [Framing.items_of (Framing.succeeds he),clientExchange,ite_eq_left rfl,fa]
      rfl


@[expose] public def Located (tape : Bytes) (off : Nat) (x : KeyShareEntry × PrivateKey) : Prop :=
  ∃ a coins b : Bytes, tape = a ++ coins ++ b ∧ a.length = off ∧
    coins.length = clientWidth x.1.group ∧
    clientExchange x.1.group coins = some (x.1.key_exchange.items,x.2)

private theorem Located.shift {rest : Bytes} {off : Nat} {x : KeyShareEntry × PrivateKey}
    (h : Located rest off x) (pre : Bytes) : Located (pre ++ rest) (pre.length + off) x := by
  obtain ⟨a,coins,b,rfl,len,exactLen,computed⟩ := h
  exact ⟨pre ++ a,coins,b,by simp only [List.append_assoc], by rw [List.length_append,len],
    exactLen,computed⟩

@[expose] public def start (gs : List NamedGroup) (j : Nat) : Nat :=
  ((gs.take j).map clientWidth).sum

private theorem all_keys (gs : List NamedGroup) (saved : List (KeyShareEntry × PrivateKey))
    {keys : List (KeyShareEntry × PrivateKey)}
    (h : Runs (List.mapM.loop keyShare gs saved) t keys u) :
    ∃ head : Bytes, payload (events t) = head ++ payload (events u) ∧
      head.length = (gs.map clientWidth).sum ∧
      ∀ x ∈ keys, x ∈ saved ∨ ∃ j, j < gs.length ∧
        Located (payload (events t)) (start gs j) x := by
  induction gs generalizing saved t with
  | nil =>
    obtain ⟨rfl,rfl⟩ := Runs.pure_iff.mp h
    exact ⟨[],rfl,rfl,fun _ hx => .inl (List.mem_reverse.mp hx)⟩
  | cons g gs ih =>
    obtain ⟨key,_,hk,rest⟩ := Runs.bind_iff.mp h
    obtain ⟨coins,front,len,computed⟩ := one hk
    obtain ⟨tail,more,width,selected⟩ := ih (key :: saved) rest
    refine ⟨coins ++ tail,by rw [front,more,List.append_assoc],?_,?_⟩
    · rw [List.length_append,len,width,List.map_cons,List.sum_cons]
    intro x hx
    rcases selected x hx with here | ⟨j,lt,later⟩
    · rcases List.mem_cons.mp here with rfl | mem
      · refine .inr ⟨0,Nat.succ_pos _,[],coins,_,front,rfl,?_,?_⟩
        · rw [share_group hk]; exact len
        · rw [share_group hk]; exact computed
      · exact .inl mem
    · refine .inr ⟨j+1,Nat.succ_lt_succ lt,?_⟩
      rw [front]
      have shifted := later.shift coins
      rw [len] at shifted
      exact shifted

@[expose] public def Sized : Step → Prop
  | .action (.draw _ n) reply => reply.length = n
  | _ => True

public theorem replay_sized {rs : List Receipt} {tape : Bytes} (fit : volume rs ≤ tape.length)
    (z : Step) (mem : z ∈ (replay tape rs).map Receipt.event) : Sized z := by
  induction rs generalizing tape with
  | nil => cases mem
  | cons x xs ih =>
    change x.count + volume xs ≤ tape.length at fit
    rw [replay,List.map_cons] at mem
    rcases List.mem_cons.mp mem with rfl | later
    · change (tape.take x.count).length = x.count
      rw [List.length_take]; omega
    · exact ih (by rw [List.length_drop]; omega) later

private theorem first {out : Bytes} (sized : ∀ z ∈ events t, Sized z)
    (ran : Runs (buildClientHello cfg) t (hello,out) u) :
    ∃ pre : Bytes, payload (events t) = pre ++ payload (events u) ∧
      pre.length = 64 + (cfg.keyShareGroups.map clientWidth).sum ∧
      ∀ x ∈ hello.keys, ∃ j, j < cfg.keyShareGroups.length ∧
        Located (payload (events t)) (64 + start cfg.keyShareGroups j) x := by
  unfold buildClientHello at ran
  obtain ⟨nonce,_,a,ran⟩ := Runs.bind_iff.mp ran
  obtain ⟨sid,drawEnd,b,ran⟩ := Runs.bind_iff.mp ran
  obtain ⟨_,mid,keys,ran⟩ := Runs.bind_iff.mp ran
  obtain ⟨_,_,check,ran⟩ := Runs.bind_iff.mp ran
  obtain ⟨⟨_,_⟩,_,made,last⟩ := Runs.bind_iff.mp ran
  obtain ⟨eq,fin⟩ := Runs.pure_iff.mp last
  cases eq
  have endEq : mid = u := (internal check).2.trans ((internal made).2.trans fin)
  subst mid
  obtain ⟨front,cut,width,all⟩ := all_keys cfg.keyShareGroups [] keys
  rw [Runs.perform_iff.mp a,Runs.perform_iff.mp b] at sized ⊢
  have n : nonce.length = 32 := sized _ List.mem_cons_self
  have m : sid.length = 32 := sized _ (List.mem_cons_of_mem _ List.mem_cons_self)
  have len : (nonce ++ sid).length = 64 := by rw [List.length_append,n,m]
  change ∃ pre, nonce ++ (sid ++ payload (events drawEnd)) = pre ++ _ ∧ _ ∧ ∀ x ∈ _, ∃ j, _ ∧
    Located (nonce ++ (sid ++ payload (events drawEnd))) _ x
  refine ⟨(nonce ++ sid) ++ front, by rw [cut]; simp only [List.append_assoc],
    by rw [List.length_append,len,width],?_⟩
  intro x hx
  obtain ⟨j,lt,located⟩ := (all x hx).resolve_left (by simp)
  have got := located.shift (nonce ++ sid)
  rw [len,List.append_assoc] at got
  exact ⟨j,lt,got⟩

/-- A server-selected retry group can be adaptive. Its position is fixed. -/
public theorem hello_position (h : b.Hellos cfg t hello u) (sized : ∀ z ∈ events t, Sized z) :
    ∀ x ∈ hello.keys, ∃ j, j ≤ cfg.keyShareGroups.length ∧
      Located (payload (events t)) (64 + start cfg.keyShareGroups j) x := by
  obtain ⟨initial,tail,made,more⟩ := h
  obtain ⟨pre,front,width,keys⟩ := first sized made
  have old : ∀ x ∈ initial.keys, ∃ j, j ≤ cfg.keyShareGroups.length ∧
      Located (payload (events t)) (64 + start cfg.keyShareGroups j) x := by
    intro x hx
    obtain ⟨j,lt,got⟩ := keys x hx
    exact ⟨j,Nat.le_of_lt lt,got⟩
  split at more
  · rw [more.2.2]; exact old
  obtain ⟨_,rest,rfl,_,again⟩ := more
  unfold buildClientHello2 at again
  dsimp only at again
  split at again
  · obtain ⟨_,_,use,again⟩ := Runs.bind_iff.mp again
    obtain ⟨rfl,_⟩ := Runs.pure_iff.mp use
    obtain ⟨⟨_,_⟩,_,made,last⟩ := Runs.bind_iff.mp again
    obtain ⟨eq,_⟩ := Runs.pure_iff.mp last
    cases eq
    exact old
  · obtain ⟨_,_,group,again⟩ := Runs.bind_iff.mp again
    obtain ⟨_,keyTail,key,again⟩ := Runs.bind_iff.mp again
    obtain ⟨_,_,use,again⟩ := Runs.bind_iff.mp again
    obtain ⟨rfl,_⟩ := Runs.pure_iff.mp use
    obtain ⟨⟨_,_⟩,_,made,last⟩ := Runs.bind_iff.mp again
    obtain ⟨eq,_⟩ := Runs.pure_iff.mp last
    cases eq
    obtain ⟨_,rfl⟩ := internal group
    obtain ⟨coins,cut,len,computed⟩ := one key
    intro x hx
    cases List.mem_singleton.mp hx
    change payload (events t) = pre ++ payload (events rest) at front
    refine ⟨cfg.keyShareGroups.length,Nat.le_refl _,pre,coins,payload (events keyTail),?_,?_,?_,?_⟩
    · rw [front,cut,List.append_assoc]
    · rw [start,List.take_length]; exact width
    · rw [share_group key]; exact len
    · rw [share_group key]; exact computed

end TlsAuthentication.Foundations.Origins.ShareCases
