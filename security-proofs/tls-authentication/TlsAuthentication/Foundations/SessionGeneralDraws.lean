module

public import TlsAuthentication.Foundations.SessionGeneralKeys
import all TlsAuthentication.Foundations.SessionGeneralKeys
import all TlsAuthentication.Foundations.Channel
import all TlsAuthentication.Foundations.SessionGeneralClient
import all TlsAuthentication.CertificateEvent
import all TlsAuthentication.Foundations.CaptureWire
import all TlsAuthentication.Foundations.SignatureTag
import all TlsAuthentication.Handshake
import all tls.Messages.ClientHello
import all tls.Messages.Session
import all tls.Messages.KeyExchange
import all tls.Messages.HelloChecks
import all tls.Messages.Extensions
import all tls.ClientComp
import all tls.KeySchedule
import all tls.Wire
import all tls.WireTheorems
import all tls.Wire.Presentation
import all tls.Wire.PresentationTheorems

/-!
# Locating the client's exchange coins on the captured trace

Both the plain and hybrid exchange input here use exactly the bytes
drawn by the client program, in the order required by the channel game.
-/

namespace TlsAuthentication.Foundations.Origins
open Targets Experiment Composition Spec.TlsConn Spec.TlsClient Spec.Tlsext Spec.Tlsext.Presentation
open Recorder

variable {Ω S A : Type} {g : Game Ω S A} {plan : ServicePlan S} {a : A}
  {ω : Ω} {v : Observation} {last : State} {r : Recorder} {t u : Trace} {b c : Wire}
  {peer : ServerSend} {w : Flight} {op : Signing} {cfg : Config}
  {hello : Hello} {s : Session} {sh : ServerHello}

open Channel

/-- A particular block of private draws, with positions in this trace. -/
@[expose] public def ShareDraws (t : Trace) (group : NamedGroup) (coins : Bytes) : Prop :=
  ∃ pre post : Trace,
    (group = NamedGroup.x25519 ∧
      t = pre ++ [.action (.draw .privateDrbg 32) coins] ++ post) ∨
    (group = NamedGroup.X25519MLKEM768 ∧ ∃ seed scalar : Bytes,
      seed.length = 64 ∧ scalar.length = 32 ∧ coins = seed ++ scalar ∧
      t = pre ++ [.action (.draw .privateDrbg 64) seed,
        .action (.draw .privateDrbg 32) scalar] ++ post)

private theorem fixed_length {bs : Bytes} {v : Vector UInt8 32}
    (h : vector32? bs = some v) : bs.length = 32 := by
  unfold vector32? at h
  split at h
  · assumption
  · contradiction

private theorem internal {α : Type} {x : Option α} {a : α}
    (h : Runs (orInternal x) t a u) : x = some a ∧ t = u := by
  cases x with
  | none => cases h
  | some x => cases h; exact ⟨rfl,rfl⟩

private theorem hybrid {seed scalar : Bytes} {d z a : Vector UInt8 32}
    (hd : vector32? (seed.take 32) = some d) (hz : vector32? (seed.drop 32) = some z)
    (ha : vector32? scalar = some a) :
    seed.length = 64 ∧ scalar.length = 32 ∧
    fixed 32 ((seed ++ scalar).take 32) = some d ∧
    fixed 32 (((seed ++ scalar).drop 32).take 32) = some z ∧
    fixed 32 ((seed ++ scalar).drop 64) = some a := by
  have n := fixed_length hz
  have m := n
  rw [List.length_drop] at m
  have len : seed.length = 64 := by omega
  refine ⟨len,fixed_length ha,?_,?_,?_⟩
  · rw [List.take_append_of_le_length (by omega)]; exact hd
  · rw [List.drop_append_of_le_length (by omega),List.take_append_of_le_length (by omega),
      List.take_of_length_le (by omega)]
    exact hz
  · rw [← len,List.drop_left]
    exact ha

private theorem Generated.draws {x : KeyShareEntry × PrivateKey}
    (gen : Generated t x) :
    ∃ coins, ShareDraws t x.1.group coins ∧ coins.length = clientWidth x.1.group ∧
      clientExchange x.1.group coins = some (x.1.key_exchange.items,x.2) := by
  obtain ⟨pre,input,rest,cut,ran⟩ := gen
  generalize hg : x.1.group = group at ran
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
    obtain ⟨rfl,_⟩ := Runs.pure_iff.mp ran
    obtain ⟨hd,rfl⟩ := internal getD
    obtain ⟨hz,rfl⟩ := internal getZ
    obtain ⟨ha,_⟩ := internal getA
    obtain ⟨n,m,fd,fz,fa⟩ := hybrid hd hz ha
    have grp := eq_of_beq groupEq
    subst group
    refine ⟨seed ++ scalar,⟨pre,tail,.inr ⟨rfl,seed,scalar,n,m,rfl,?_⟩⟩,?_,?_⟩
    · rw [cut,Runs.perform_iff.mp drawSeed,Runs.perform_iff.mp drawScalar,List.append_assoc]
      rfl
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
    obtain ⟨rfl,_⟩ := Runs.pure_iff.mp ran
    obtain ⟨ha,_⟩ := internal getA
    have grp := eq_of_beq groupEq
    subst group
    refine ⟨scalar,⟨pre,tail,.inl ⟨rfl,?_⟩⟩,fixed_length ha,?_⟩
    · rw [cut,Runs.perform_iff.mp draw,List.append_assoc]
      rfl
    · change clientExchange NamedGroup.x25519 scalar = some (entry.items,.x25519 a)
      have fa : fixed 32 scalar = some a := ha
      rw [Framing.items_of (Framing.succeeds he),clientExchange,ite_eq_left rfl,fa]
      rfl

end TlsAuthentication.Foundations.Origins
