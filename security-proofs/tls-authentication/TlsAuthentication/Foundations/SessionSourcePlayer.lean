module

public import TlsAuthentication.Foundations.SessionSourceReserve
import all TlsAuthentication.Foundations.SessionCutGame
import all TlsAuthentication.Foundations.SessionSealTest
import all TlsAuthentication.Foundations.SessionProductLaw
import all TlsAuthentication.Foundations.SessionProductSlice
import all TlsAuthentication.Foundations.Channel
import all TlsAuthentication.Foundations.Oracle
import all TlsAuthentication.Foundations.Service
import all tls.Records.Keys
import all tls.Messages.Session
import all tls.KeySchedule
import all tls.Wire

/-!
# Actual execution and independent compilation of the seal queries

The original service inputs determine the plaintext prefix and the
actual expansion supplies the Finished suffix. The same code consumes
a replacement suffix from the complement of an ideal key interval.
-/

namespace TlsAuthentication.Foundations.Origins.SessionCut.Batch
open Targets Composition Experiment Spec.TlsConn Spec.Tlsext Spec.Tls13 Service
open Channel Oracle SessionBridge SessionProduct

variable {Ω S A : Type} {g : Game Ω S A} {d : Deployment Ω S}
  {plan : ServicePlan S} {en : Enrollment Ω} {q : Resources}
  {n id : Nat} {peer : ServerSend} {b : Wire} {s : Suite}

private theorem seal_run {parts : List Bytes} {tx : Ledger} {key iv : Bytes}
    (seals : SealedUsing s key iv 0 parts tx) (last : Instruction) :
    Oracle.run (player parts last) [] (sealStep s key iv none) {} =
      (⟨parts.length,tx.reverse⟩,eval last (replies tx)) := by
  have played := SessionCut.execute seals (asks seals []) []
  simp only [List.nil_append,List.append_nil,Nat.zero_add] at played
  unfold Oracle.run
  dsimp only [player]
  rw [played]

/-- Replaying the literal queries on the real service key and IV
returns the exact public record ledger, in the oracle's reverse order.
The terminal instruction can be chosen arbitrarily. -/
public theorem issued_run (honest : HonestServer g plan) (a : A) (ω : Ω)
    (v : Observation) (issued : Issued (g.log a ω v) id peer b) :
    let sess := peer.beforeFinished
    let s := sess.suite
    let k := sess.serverHandshakeSecret
    let tx := outgoing id (g.log a ω v)
    let hs := handshakeSecret s (earlySecret s (zeroString s)) sess.sharedSecret
    let answer := expanded s hs 1 sess.helloTranscript
    ∃ src prior packet after, inputs id (g.log a ω v) = prior ++ packet :: after ∧
      inspect g.server plan (g.initial ω) id prior = none ∧
      (∀ later, inspect g.server plan (g.initial ω) id (prior ++ packet :: later) =
        some (s,src)) ∧
      sess.transcript = src.transcript s ∧
      (∀ fk, src.parts s fk = src.fragments s fk) ∧
      answer.take (keyWidth s) = material k ∧ answer.drop (keyWidth s) = macKey k ∧
      let parts := src.parts s (answer.drop (keyWidth s))
      parts.flatten = b.encryptedFlight ∧
      ∀ last, Oracle.run (player parts last) []
        (sealStep s (TrafficKeys.mk k 0).key (TrafficKeys.mk k 0).iv none) {} =
          (⟨parts.length,tx.reverse⟩,eval last (replies tx)) := by
  obtain ⟨src,built,_,msg,_,full,eq,seals⟩ := issued_source honest a ω v issued
  obtain ⟨prior,packet,after,cut,empty,stable⟩ := inspect_prefix built
  dsimp only
  have len : (material peer.beforeFinished.serverHandshakeSecret).length =
      keyWidth peer.beforeFinished.suite := by
    rw [material,List.length_append,TrafficKeys.key,TrafficKeys.iv,Vector.length_toList,
      Vector.length_toList]
    rfl
  rw [expand_server,List.take_left' len,List.drop_left' len]
  exact ⟨src,prior,packet,after,cut,empty,stable,msg,full,rfl,rfl,eq,seal_run seals⟩

/-- The eligible player and its entire description are independent of
this interval. This uses the actual product law and its fixed bounds. -/
@[expose] public def serviceChallenge (cost : Adequate d plan en q) (id : Nat) (s : Suite)
    (paths : Nat → Outside Ω → List Bytes) (selectors : Nat → Outside Ω → Selector q)
    (i : Nat) (room : i + keyWidth s ≤ n) :
    Challenge (law d.law q n) q.records (keyWidth s) :=
  let f := serviceFamily d plan id s paths selectors
  reserveChallenge d.law q n i (keyWidth s) room fun aux =>
    ⟨player (f.parts i aux) (f.test i aux).last,(f.test i aux).eligible cost (f.limit _ _)⟩

public theorem serviceChallenge_queries (cost : Adequate d plan en q) (id : Nat) (s : Suite)
    (paths : Nat → Outside Ω → List Bytes) (selectors : Nat → Outside Ω → Selector q)
    (i : Nat) (room : i + keyWidth s ≤ n) (x : Draw Ω) :
    let ch := serviceChallenge cost id s paths selectors i room
    let aux := outside i (keyWidth s) x
    ch.tape x = slice i (keyWidth s) x ∧
    ∀ src, inspect d.server plan (d.initial (project x)) id (paths i aux) = some (s,src) →
      ∀ past, (ch.player x).val.queries.map (fun u => (eval u past).left) =
        (src.parts s (slice (i + keyWidth s) s.hash.L x)).map
          (fun body => request ContentType.handshake body 0) := by
  refine ⟨rfl,fun src built past => ?_⟩
  let aux := outside i (keyWidth s) x
  let f := serviceFamily d plan id s paths selectors
  have same : f.parts i aux = src.parts s (slice (i + keyWidth s) s.hash.L x) := by
    change (match inspect d.server plan (d.initial (project x)) id (paths i aux) with
      | none => []
      | some (suite,source) => source.parts suite (finishedBytes s aux)) = _
    rw [built]
    change src.parts s (finishedBytes s (outside i (keyWidth s) x)) = _
    rw [finished_slice]
  change (player (f.parts i aux) (f.test i aux).last).queries.map _ = _
  rw [same]
  exact Source.literal_queries _ _ _ _ _

end TlsAuthentication.Foundations.Origins.SessionCut.Batch
