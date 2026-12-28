module

public import TlsAuthentication.Foundations.SessionBridgeSwap
public import TlsAuthentication.Finished
import all TlsAuthentication.Foundations.Channel
import all TlsAuthentication.Foundations.Oracle
import all TlsAuthentication.Handshake
import all tls.Messages.Session
import all tls.Messages.Authentication
import all tls.KeySchedule

/-!
# Finished verification and the original one-query oracle

For an eligible player the only possible query is evaluated before any
answer is received. It suffices to compare the actual transcript digest
to that single query payload. No claim about collisions is used here.
-/

namespace TlsAuthentication.Foundations.Origins.SessionBridge
open Targets Composition Oracle Channel Spec.Tls13 Spec.TlsConn Spec.Tlsext

variable {s : Suite} {key messages body : Bytes} {p : Player}

/-- The verification equation once a game has supplied a Finished key.
The real TLS computation instantiates this with its derived key. -/
@[expose] public def FinishedCheck (s : Suite) (key messages body : Bytes) : Prop :=
  body = (Spec.Hmac.hmac s.hash key (transcriptHash s messages)).toList

public theorem expected_check (sess : Session) :
    FinishedCheck sess.serverHandshakeSecret.suite (finishKey sess.serverHandshakeSecret.suite sess.serverHandshakeSecret.secret)
      sess.transcript (expectedFinished sess) := by
  unfold FinishedCheck expectedFinished verifyData finishKey
  rfl

public theorem verified_finished {sess after : Session} {msg : Handshake}
    (ok : verifyServerFinished sess msg = .ok after) :
    FinishedCheck sess.serverHandshakeSecret.suite (finishKey sess.serverHandshakeSecret.suite sess.serverHandshakeSecret.secret)
      sess.transcript msg.body.items := by
  rw [(finished_iff.mp ok).1]
  exact expected_check _

public theorem checked_finished {w : Flight} {cfg : Config} {atCert : Trace → Prop}
    (checked : w.CheckedAt cfg atCert) :
    FinishedCheck w.signedSession.serverHandshakeSecret.suite
      (finishKey w.signedSession.serverHandshakeSecret.suite w.signedSession.serverHandshakeSecret.secret)
      w.signedSession.transcript w.finished.body.items := by
  rw [checked.2.2.2.2.1]
  exact expected_check _

/-- A copied transcript digest and Finished body, with a digest different
from the first (and only possible) query. -/
@[expose] public def CopiesFinished (s : Suite) (p : Player) (key messages body : Bytes) : Prop :=
  let out := (run p [] (tagStep s key) []).2
  out.left = transcriptHash s messages ∧ out.right = body ∧
    ∀ u ∈ p.queries, (eval u []).left ≠ transcriptHash s messages

private theorem unasked (one : p.queries.length ≤ 1) (copy : CopiesFinished s p key messages body) :
    transcriptHash s messages ∉ (run p [] (tagStep s key) []).1 := by
  have diff := copy.2.2
  cases qs : p.queries with
  | nil => simp only [run, qs, List.foldl_nil, List.not_mem_nil, not_false_eq_true]
  | cons u us =>
    rw [qs, List.length_cons] at one
    have empty : us = [] := List.length_eq_zero_iff.mp (by omega)
    subst us
    have first := diff u (by rw [qs]; exact List.mem_cons_self)
    simp only [run, qs, List.foldl_cons, List.foldl_nil, tagStep]
    split <;> simp [Ne.symm first]

/-- This condition also applies on an ideal replacement of the key.
It uses no assertion that a fresh game key can be derived by TLS. -/
@[expose] public def FreshFinished (s : Suite) (p : Player) (key : Bytes) : Prop :=
  ∃ messages body, FinishedCheck s key messages body ∧ CopiesFinished s p key messages body

public theorem finish_event {q : Resources} (eligible : Eligible (q.limits 1) p)
    (fresh : FreshFinished s p key) : tagForgery s p key := by
  obtain ⟨messages, body, checked, copy⟩ := fresh
  have absent := unasked eligible.1 copy
  unfold tagForgery
  dsimp only
  rw [copy.1, copy.2.1]
  refine ⟨?_, absent, checked⟩
  rw [transcriptHash, Vector.length_toList]

public theorem checked_event {q : Resources} {w : Flight} {cfg : Config} {atCert : Trace → Prop}
    (eligible : Eligible (q.limits 1) p) (checked : w.CheckedAt cfg atCert)
    (copy : CopiesFinished w.signedSession.serverHandshakeSecret.suite p
      (finishKey w.signedSession.serverHandshakeSecret.suite w.signedSession.serverHandshakeSecret.secret)
      w.signedSession.transcript w.finished.body.items) :
    tagForgery w.signedSession.serverHandshakeSecret.suite p
      (finishKey w.signedSession.serverHandshakeSecret.suite w.signedSession.serverHandshakeSecret.secret) :=
  finish_event (q := q) eligible ⟨_, _, checked_finished checked, copy⟩

end TlsAuthentication.Foundations.Origins.SessionBridge
