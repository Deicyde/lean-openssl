module

public import TlsAuthentication.Foundations.SessionSourcePreview
import all TlsAuthentication.Foundations.SessionProductChannel
import all TlsAuthentication.Foundations.SessionProductSlice
import all TlsAuthentication.Foundations.SessionProductExpand
import all TlsAuthentication.Foundations.SessionSealReserve
import all TlsAuthentication.Foundations.SessionSealSchedule
import all TlsAuthentication.Foundations.Channel
import all TlsAuthentication.Foundations.Oracle
import all TlsAuthentication.Foundations.Service
import all TlsAuthentication.Targets.Game
import all tls.Messages.Session
import all tls.KeySchedule
import all Spec

/-!
# A fixed path policy for the original adaptive experiment

For a specified slot, execute the reference prefix on the original
marginal of the joint experiment. Every possible schedule position uses
this same path policy. The only program parameter is the terminal
selector. An arbitrary new game can have a different client path.
-/

namespace TlsAuthentication.Foundations.Origins.SessionCut.Batch
open Targets Composition Experiment Spec.TlsConn Spec.Tlsext Spec.Tls13 Service
open Channel Oracle SessionBridge SessionProduct

variable {Ω S : Type} {d : Deployment Ω S} {plan : ServicePlan S} {a : d.Attacker}
  {q : Resources} {en : Enrollment Ω} {n id : Nat} {x : Draw Ω}
  {v : Observation} {peer : ServerSend} {b : Wire}

@[expose] public def originalPath (d : Deployment Ω S) (plan : ServicePlan S)
    (id : Nat) (a : d.Attacker) (_ : Nat) (aux : Outside Ω) : List Bytes :=
  (preview d.game plan id a aux.1.1.1).getD []

@[expose] public def originalFamily (d : Deployment Ω S) (plan : ServicePlan S)
    (id : Nat) (a : d.Attacker) (s : Suite) (selectors : Nat → Outside Ω → Selector q) :
    Family Ω q :=
  serviceFamily d plan id s (originalPath d plan id a) selectors

/-- On a supported draw with actual issuance, every server handshake
row of every eligible ideal expansion run supplies a well-defined
counterpart to the service's literal requests. Only the Finished key
is replaced in the fragments. The key and IV subinterval is the tape
of an independent eligible player. -/
public theorem adaptive_row (cost : Adequate d plan en q) (honest : HonestServer d.game plan)
    (hw : (law d.law q n).support x)
    (done : Composition.execute (spec d.address) (d.game.sample a (project x)).input = .done v)
    (issued : Issued (d.game.log a (project x) v) id peer b)
    (fit : scheduleWidth peer.beforeFinished.suite ≤ n)
    (selectors : Nat → Outside Ω → Selector q) :
    let s := peer.beforeFinished.suite
    let k := peer.beforeFinished.serverHandshakeSecret
    let tx := outgoing id (d.game.log a (project x) v)
    let f := originalFamily d plan id a s selectors
    ∃ src, precompute d.game plan id a (project x) = some (s,src) ∧
      src.transcript s = peer.beforeFinished.transcript ∧
      SealedPackets k 0 (src.fragments s (macKey k)) tx ∧
      ∀ (p : EligiblePlayer (q.limits 16)) (key : s.hash.Digest) (row : SessionProduct.Entry),
        row.1.1 = 1 →
        row ∈ (Oracle.run p.val [] (expandStep s key true)
          {coins := (slice 0 (scheduleWidth s) x).drop s.hash.L}).1.used →
        ∃ i, i + blockWidth s ≤ scheduleWidth s ∧
          ∃ room : i + keyWidth s ≤ n,
            let aux := outside i (keyWidth s) x
            let ch := serviceChallenge cost id s (originalPath d plan id a) selectors i room
            let parts := src.fragments s (row.2.drop (keyWidth s))
            ch.tape x = row.2.take (keyWidth s) ∧
            (row.2.drop (keyWidth s)).length = s.hash.L ∧ f.parts i aux = parts ∧
            (ch.player x).val = player parts (selectors i aux).last ∧
            ∀ past, (ch.player x).val.queries.map (fun u => (eval u past).left) =
              parts.map (fun body => request ContentType.handshake body 0) := by
  obtain ⟨src,computed,_,transcript,_,full,_,seals⟩ := precompute_issued honest done issued
  rw [full] at seals
  refine ⟨src,computed,transcript.symm,seals,?_⟩
  intro p key row server mem
  let s := peer.beforeFinished.suite
  let paths := originalPath d plan id a
  obtain ⟨i,room,_,left,right,len,asks⟩ :=
    server_row d plan id s paths selectors fit hw p key row server mem
  have cap : i + keyWidth s ≤ n := by
    exact Nat.le_trans (Nat.le_trans (Nat.add_le_add_left (Nat.le_add_right _ _) _) room) fit
  let aux := outside i (keyWidth s) x
  have restored : inspect d.server plan (d.initial (project x)) id (paths i aux) = some (s,src) := by
    change inspect d.server plan (d.initial (project x)) id
      ((preview d.game plan id a (project x)).getD []) = _
    unfold precompute at computed
    cases e : preview d.game plan id a (project x) with
    | none => rw [e] at computed; contradiction
    | some packets => rw [e] at computed; exact computed
  obtain ⟨parts,commands⟩ := asks src restored
  rw [full] at parts commands
  refine ⟨i,room,cap,left.symm,?_,parts,?_,commands⟩
  · rw [right]
    exact len
  · exact congrArg (fun ps => player ps (selectors i aux).last) parts

end TlsAuthentication.Foundations.Origins.SessionCut.Batch
