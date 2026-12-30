module

public import TlsAuthentication.Foundations.SessionAttemptsFlight
public import TlsAuthentication.Foundations.AnnotateConnect
import all TlsAuthentication.Foundations.ReadPhysical
import all TlsAuthentication.Foundations.ReadOpen
import all TlsAuthentication.Foundations.AnnotateConnect
import all TlsAuthentication.Foundations.CaptureRun
import all tls.Records.Input
import all tls.Records.Protection
import all tls.Records.ProtectionTheorems
import all tls.Records.Keys
import all tls.Connection.State
import all tls.Connection.Driver
import all tls.Connection
import all tls.Wire.PresentationTheorems
import all tls.Wire.Presentation
import all tls.Wire
import all HostComp
import all Partial
import all Spec

/-!
# A complete protected read in a live connect must authenticate

The read is located by a finite path through the actual monadic binds.
An earlier operation on that path is evaluated using exactly the same
host replies and counters. No condition on the result of the candidate
read itself appears in the path.
-/

namespace TlsAuthentication.Foundations.Origins.SessionCut
open Targets Composition Experiment Spec.TlsConn Spec.Tlsext Spec.Tlsrecord
open Targets.Recorder Bridge

variable {α β : Type} {ans : Spec.Answers} {env : Env} {m n : Count}
  {s t atRead : State} {k : TrafficKeys} {h : Header} {body rest : Bytes}

/-- Locate a physical read under an arbitrary finite chain of binds.
In particular this covers the iterations exposed by unfolding a finite
record loop, without guessing the number of host requests it has made. -/
public inductive ReadsAt (ans : Spec.Answers) (env : Env) (atRead : State) :
    {α : Type} → Count → State → AlertOp α → Prop where
  | here {n : Count} : ReadsAt ans env atRead n atRead readRecord
  | left {α β : Type} {n : Count} {s : State} {p : AlertOp α} {f : α → AlertOp β}
      (inside : ReadsAt ans env atRead n s p) :
      ReadsAt ans env atRead n s (p >>= f)
  | right {α β : Type} {n m : Count} {s t : State} {x : α} {p : AlertOp α} {f : α → AlertOp β}
      (before : At ans n p env s x t m) (inside : ReadsAt ans env atRead m t (f x)) :
      ReadsAt ans env atRead n s (p >>= f)

public theorem ReadsAt.successful {p : AlertOp α} {x : α}
    (path : ReadsAt ans env atRead n s p) (run : At ans n p env s x t m) :
    ∃ item after, Ok readRecord env atRead item after := by
  induction path generalizing t m with
  | here => exact ⟨_,_,at_ok run⟩
  | left _ ih =>
    obtain ⟨y,z,c,head,_⟩ := at_bind run
    exact ih head
  | right before _ ih =>
    obtain ⟨y,z,c,head,tail⟩ := at_bind run
    cases before.symm.trans head
    exact ih tail

/-- If a complete application-data packet is sitting at a keyed read,
a successful return from that read implies the actual indexed tag test. -/
public theorem read_authenticated {item : Option RecordContent}
    (keyed : s.records.readKeys = some k) (app : h.type = ContentType.application_data)
    (input : s.transport.input = Codec.encode h ++ body ++ rest)
    (len : h.length.toNat = body.length) (run : Ok readRecord env s item t) :
    Channel.authenticated k.secret.suite k.key k.iv k.seq.toNat (Codec.encode h ++ body) := by
  have decoded : decode (α := Header) s.transport.input = some (h,body ++ rest) := by
    apply (LawfulCodec.decode_eq_some_iff _ _ _).mpr
    rw [input,List.append_assoc]
  have enough : ¬ (body ++ rest).length < body.length := by
    rw [List.length_append]; omega
  unfold readRecord readWith at run
  obtain ⟨_,_,get,run⟩ := alert_bind run
  obtain ⟨rfl,rfl⟩ := alert_get get
  simp only [decoded] at run
  obtain ⟨_,_,checked,run⟩ := alert_bind run
  obtain ⟨_,rfl⟩ := Recorder.except_ok checked
  rw [len,ite_eq_right enough,List.take_left] at run
  obtain ⟨_,_,modify,run⟩ := alert_bind run
  obtain ⟨⟨frag,keys⟩,_,opened,_⟩ := alert_bind run
  have ok := (Recorder.except_ok opened).1
  have tag : (h.type == ContentType.change_cipher_spec) = false := by
    rw [app]; decide
  simp only [openFragment,tag,Bool.false_and,Bool.false_eq_true,↓reduceIte,keyed] at ok
  split at ok
  · rename_i iv
    cases check : unprotect k.secret.suite k.key k.iv iv k.seq (Codec.encode h ++ body) with
    | error e => rw [check] at ok; cases ok
    | ok inner =>
      have small := Recorder.sequence (k := k) check
      exact Channel.authenticated_of_unprotect (hiv := iv) small (by
        rw [UInt64.ofNat_toNat]; exact check)
  · contradiction

end TlsAuthentication.Foundations.Origins.SessionCut
