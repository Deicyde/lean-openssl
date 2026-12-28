module

public import TlsAuthentication.Foundations.HelloPrefix
public import TlsAuthentication.Foundations.HelloSecret
public import TlsAuthentication.Foundations.SignedAgreementTransfer
import all TlsAuthentication.Targets.Client
import all tls.ClientComp
import all tls.Messages.KeyExchange
import all tls.Connection.State
import all Spec

/-! # Recorders agree on the effective offer, including retries -/

namespace TlsAuthentication.Targets
open Spec.TlsConn Spec.Tlsext Composition Experiment Foundations Recorder.Progress

variable {addr : Vector UInt8 4} {r r' : Recorder} {x : Sample} {v : Observation}
  {last last' : State} {b b' : Wire} {w w' : Flight} {t t' : Trace}

private def beforeSecond (xs : List Reply) (out : Bytes) (msg : Incoming)
    (ys : List Reply) (second : Bytes) : Trace :=
  xs.map event ++ sent out :: .incoming msg :: .action .sendChangeCipherSpec () ::
    (ys.map event ++ [sent second])

private theorem mark_second (xs ys : List Reply) (out second : Bytes) (msg : Incoming) :
    mark (beforeSecond xs out msg ys second) = 1 := by
  unfold beforeSecond
  rw [mark_append,mark_event]
  change 0 + (mark (ys.map event ++ [sent second]) + 1) = 1
  rw [mark_append,mark_event]
  rfl

private theorem replies_second (xs ys : List Reply) (out second : Bytes) (msg : Incoming) :
    replies (beforeSecond xs out msg ys second) = xs ++ ys := by
  unfold beforeSecond
  rw [replies_append,replies_event]
  change xs ++ replies (ys.map event ++ [sent second]) = _
  rw [replies_append,replies_event]
  exact congrArg (xs ++ ·) (List.append_nil ys)

private theorem same_retry {m m' : Incoming} {offer : Hello} {a a' : ServerHello}
    (same : m.toHandshake = m'.toHandshake)
    (l : readHelloRetryRequest offer m = .ok (some a))
    (r : readHelloRetryRequest offer m' = .ok (some a')) : a = a' := by
  cases m; cases m'
  cases same
  exact Option.some.inj (Except.ok.inj (l.symm.trans r))

public theorem Captured.agree_hellos (h : Captured r addr x v last t b w)
    (h' : Captured r' addr x v last' t' b' w') (bio : b.FromBIO v last w)
    (bio' : b'.FromBIO v last' w') (limit : firstHelloSize x.config ≤ Spec.Tlsrecord.maxPlaintextLength)
    {a a' : Hello} {tail tail' : Trace}
    (l : b.Hellos x.config t a tail) (u : b'.Hellos x.config t' a' tail') : a = a' := by
  obtain ⟨first,left,one,rest⟩ := l
  obtain ⟨first',right,one',rest'⟩ := u
  have same := h.agree_retry h' bio bio'
  cases e : b.retry with
  | none =>
    cases e' : b'.retry with
    | some => simp [e,e'] at same
    | none =>
      rw [e] at rest
      rw [e'] at rest'
      obtain ⟨rfl,_,rfl⟩ := rest
      obtain ⟨rfl,_,rfl⟩ := rest'
      exact (first_match h h' limit one one').1
  | some pair =>
    obtain ⟨m,second⟩ := pair
    cases e' : b'.retry with
    | none => simp [e,e'] at same
    | some pair' =>
      obtain ⟨m',second'⟩ := pair'
      simp only [e,e',Option.map_some,Option.some.injEq,Prod.mk.injEq] at same
      rw [e] at rest
      rw [e'] at rest'
      obtain ⟨retry,mid,rfl,read,two⟩ := rest
      obtain ⟨retry',mid',rfl,read',two'⟩ := rest'
      obtain ⟨rfl,xs,req,c,c'⟩ := first_match h h' limit one one'
      have er := same_retry same.1 read read'
      subst retry'
      obtain ⟨ys,cut,eq⟩ := second_requests two
      obtain ⟨zs,cut',eq'⟩ := second_requests two'
      have agree := matching
        (pre := beforeSecond xs (Wire.bytes b.clientHello) m ys (Wire.bytes second))
        (pre' := beforeSecond xs (Wire.bytes b'.clientHello) m' zs (Wire.bytes second'))
        (m := b.serverHello) (m' := b'.serverHello) (post := tail) (post' := tail')
        h h' (by rw [c,cut]; simp [beforeSecond,sent])
        (by rw [c',cut']; simp [beforeSecond,sent])
        (by rw [mark_second,mark_second])
        (by rw [replies_second,replies_second,List.map_append,List.map_append,eq,eq'])
        (by rw [replies_second,List.map_append,req,eq]; exact small_both limit _ _)
      rw [replies_second,replies_second] at agree
      have yz := List.append_cancel_left agree
      subst zs
      exact (Prod.mk.inj (common_run two two' cut cut')).1

public theorem Captured.agree_secret (h : Captured r addr x v last t b w)
    (h' : Captured r' addr x v last' t' b' w') (bio : b.FromBIO v last w)
    (bio' : b'.FromBIO v last' w') (limit : firstHelloSize x.config ≤ Spec.Tlsrecord.maxPlaintextLength) :
    w.before.serverHandshakeSecret = w'.before.serverHandshakeSecret :=
  h.agree_secret_of_hellos h' bio bio' (fun _ _ _ _ => h.agree_hellos h' bio bio' limit)

public theorem secret_agreement : Signatures.SecretAgreement := by
  intro addr r r' x v last last' t t' b b' w w'
  exact Captured.agree_secret

end TlsAuthentication.Targets
