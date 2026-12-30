module

public import TlsAuthentication.Foundations.SessionAttemptsSchedule
import all TlsAuthentication.Foundations.SessionAttemptsSchedule
import all TlsAuthentication.Foundations.SessionAttemptsOutput
import all TlsAuthentication.Foundations.Projection
import all TlsAuthentication.Foundations.CaptureRun
import all TlsAuthentication.Foundations.Channel
import all TlsAuthentication.Targets.Game
import all TlsAuthentication.Experiment
import all TlsAuthentication.Composition
import all tls.Connection.State
import all tls.Messages.Session
import all tls.Records.Keys
import all Spec

/-!
# The first irreversible public decision precedes acceptance

Use chronological history, including both server responses and client
writes. No order is presumed between the two. The decision rule ignores
private entries and all client replies.
-/

namespace TlsAuthentication.Foundations.Origins.SessionCut
open Targets Composition Experiment Spec.TlsConn Spec.Tlsrecord Channel

variable {Ω S : Type} {d : Deployment Ω S} {plan : ServicePlan S} {a : d.Attacker} {ω : Ω}
  {v : Observation} {id : Nat} {l : Limits} {p : Nat × Bytes} {h : History}

private theorem invisible (prior : History) {e : Entry}
    (noWrite : (clientLog [e]).flatMap Recorder.fed = [])
    (noReply : responses id [e] = []) :
    decision l id (prior ++ [e]) = decision l id prior := by
  have empty : ledgers id [e] = [] := by rw [ledgers,noReply]; rfl
  unfold decision
  rw [ledger_append,empty,List.append_nil,client_append]
  cases (ledgers id prior).head? with
  | none => rfl
  | some tx =>
    simp only [probe,List.flatMap_append,noWrite,List.append_nil]

private theorem change_reply (prior : History) (bs : Bytes) (r r' : Result) :
    decision l id (prior ++ [.client (.bioWrite bs) r']) =
      decision l id (prior ++ [.client (.bioWrite bs) r]) := by
  unfold decision
  rw [ledger_append,ledger_append,client_append,client_append]
  have none (r : Result) : ledgers id [.client (.bioWrite bs) r] = [] := rfl
  rw [none,none]
  cases (ledgers id prior ++ []).head? with
  | none => rfl
  | some tx =>
    simp only [probe,List.flatMap_append]
    rfl

private theorem first_public (prior : History) (absent : decision l id prior = none)
    (found : decision l id (prior ++ h) = some p) :
    ∃ before bs after, decision l id before = none ∧
      ((∃ r, prior ++ h = before ++ .client (.bioWrite bs) r :: after ∧
        ∀ r' later, decision l id (before ++ .client (.bioWrite bs) r' :: later) = some p) ∨
       (prior ++ h = before ++ .output id bs :: after ∧
        ∀ later, decision l id (before ++ .output id bs :: later) = some p)) := by
  induction h generalizing prior with
  | nil =>
    rw [List.append_nil,absent] at found
    contradiction
  | cons e tail ih =>
    rw [← List.singleton_append,← List.append_assoc] at found ⊢
    cases step : decision l id (prior ++ [e]) with
    | none => exact ih _ step found
    | some packet =>
      obtain rfl := Option.some.inj ((decision_append step tail).symm.trans found)
      have visible : (clientLog [e]).flatMap Recorder.fed = [] → responses id [e] = [] → False := by
        intro silent empty
        rw [invisible prior silent empty,absent] at step
        contradiction
      cases e <;> try exact (visible rfl rfl).elim
      case client q r =>
        cases q <;> try exact (visible rfl rfl).elim
        rename_i bs
        refine ⟨prior,bs,tail,absent,.inl ⟨r,by rw [List.append_assoc,List.singleton_append],?_⟩⟩
        intro r' later
        rw [← List.singleton_append,← List.append_assoc]
        exact decision_append ((change_reply prior bs r r').trans step) later
      case output j bs =>
        have same : j = id := by
          apply Classical.byContradiction
          exact fun ne => visible rfl (by simp [responses,ne])
        subst j
        refine ⟨prior,bs,tail,absent,.inr ⟨by rw [List.append_assoc,List.singleton_append],?_⟩⟩
        intro later
        rw [← List.singleton_append,← List.append_assoc]
        exact decision_append step later

public theorem decision_first (found : decision l id h = some p) :
    ∃ before bs after, decision l id before = none ∧
      ((∃ r, h = before ++ .client (.bioWrite bs) r :: after ∧
        ∀ r' later, decision l id (before ++ .client (.bioWrite bs) r' :: later) = some p) ∨
       (h = before ++ .output id bs :: after ∧
        ∀ later, decision l id (before ++ .output id bs :: later) = some p)) :=
  first_public [] rfl found

private theorem accepting_history {srv : Server S} (program : Script) (s : S)
    (pending : History) (past : List ServerSend) {log : List (Call × Result)}
    {sent : List ServerSend}
    (branch : Composition.Branch ((compile srv program s pending).plan past) log (some sent)) :
    ∃ pre, history srv program s log = pre ++ [.client .connect (.ret 1)] := by
  induction program generalizing s pending past log with
  | stop =>
    rw [compile,Schedule.plan] at branch
    cases branch
  | client cmd next ih =>
    rw [compile,Schedule.plan] at branch
    cases branch with
    | @ask _ _ r tail w rest =>
      dsimp only at rest
      rw [history,ite_eq_right (by simp)]
      split at rest
      · rename_i accepted
        rw [ite_eq_left accepted]
        obtain ⟨q,reply⟩ := Prod.mk.inj accepted
        exact ⟨[],by rw [q,reply]; rfl⟩
      · rename_i rejected
        rw [ite_eq_right rejected]
        obtain ⟨pre,eq⟩ := ih r s [] (past ++ sends pending) rest
        exact ⟨.client cmd.call r :: pre,by rw [eq]; rfl⟩
  | corrupt key next ih =>
    rw [compile] at branch
    obtain ⟨pre,eq⟩ := ih _ s _ past branch
    exact ⟨.corrupt key :: pre,by rw [history,eq]; rfl⟩
  | server i packet next ih =>
    obtain ⟨s',reply,entries,received⟩ :
        ∃ s' reply entries, srv.receive s i packet = (s',reply,entries) := ⟨_,_,_,rfl⟩
    rw [compile,received] at branch
    obtain ⟨pre,eq⟩ := ih reply s' (pending ++ entries) past branch
    rw [history,received]
    dsimp only
    rw [eq,← List.append_assoc]
    exact ⟨_,rfl⟩

public theorem decision_before_accept
    (done : Composition.execute (spec d.address) (d.game.sample a ω).input = .done v)
    (yes : (Call.connect, Result.ret 1) ∈ v.log)
    (found : decision l id (d.game.log a ω v) = some p) :
    ∃ pre, d.game.log a ω v = pre ++ [.client .connect (.ret 1)] ∧
      ∃ before bs after, decision l id before = none ∧
        ((∃ r, pre = before ++ .client (.bioWrite bs) r :: after ∧
          ∀ r' later, decision l id (before ++ .client (.bioWrite bs) r' :: later) = some p) ∨
         (pre = before ++ .output id bs :: after ∧
          ∀ later, decision l id (before ++ .output id bs :: later) = some p)) := by
  have branch := (execute_iff.mp done).1
  obtain ⟨sent,world⟩ := (acceptance_iff (p := (d.game.sample a ω).schedule)
    (past := []) branch).mpr yes
  rw [world] at branch
  obtain ⟨pre,last⟩ := accepting_history (srv := d.server) (d.game.script a ω) (d.initial ω)
    [] [] branch
  change d.game.log a ω v = _ at last
  rw [last,invisible pre rfl rfl] at found
  exact ⟨pre,last,decision_first found⟩

/-- The joint selector on a diverging reference execution. For a fixed
slot it needs no decryption oracle and stops before accepting connect.
Only the prefix and exchange branches remain as separate alternatives. -/
public theorem cover_decision {r : Recorder} (honest : HonestServer d.game plan)
    (records : d.game.RecordFaithful r) (hw : d.law.support ω)
    (hit : d.game.AtFlight r a Divergence ω) :
    ∃ v, Composition.execute (spec d.address) (d.game.sample a ω).input = .done v ∧
      (Call.connect, Result.ret 1) ∈ v.log ∧ Fresh (d.publicInput ω) (d.game.log a ω v) ∧
      ∃ last t b w, Captured r d.address (d.game.sample a ω) v last t b w ∧ b.Binds w ∧
      (d.publicInput ω).Allows (d.publicInput ω).cfg.host w.key ∧
      ∃ op peer c, Signed (d.game.log a ω v) op peer c ∧ op.key = w.key ∧ op.sid < plan.slots ∧
        (PrefixHit b w peer c ∨ ExchangeFailed t (d.server.ephemeral (d.initial ω) op.sid) ∨
         let tx := outgoing op.sid (d.game.log a ω v)
         let k := peer.beforeFinished.serverHandshakeSecret
         let keys := TrafficKeys.mk k 0
         ∃ parts : List Bytes, parts.flatten = c.encryptedFlight ∧ tx.length = parts.length ∧
           parts.length ≤ maxSeals ∧ SealedPackets k 0 parts tx ∧
           ∃ n packet, n < tx.length ∧ (n,packet) ∉ tx ∧
             authenticated k.suite keys.key keys.iv n packet ∧
             ∃ pre, d.game.log a ω v = pre ++ [.client .connect (.ret 1)] ∧
             ∃ before bs after, decision d.limits op.sid before = none ∧
               ((∃ reply, pre = before ++ .client (.bioWrite bs) reply :: after ∧
                 ∀ r' later, decision d.limits op.sid
                   (before ++ .client (.bioWrite bs) r' :: later) = some (n,packet)) ∨
                (pre = before ++ .output op.sid bs :: after ∧
                 ∀ later, decision d.limits op.sid
                   (before ++ .output op.sid bs :: later) = some (n,packet)))) := by
  obtain ⟨v,done,yes,fresh,last,t,b,w,cap,bound,allowed,op,peer,c,signed,key,lt,cases⟩ :=
    cover_online honest records hw hit
  refine ⟨v,done,yes,fresh,last,t,b,w,cap,bound,allowed,op,peer,c,signed,key,lt,
    cases.imp_right (fun rest => rest.imp_right ?_)⟩
  rintro ⟨parts,flat,len,size,seals,n,packet,short,unused,auth,before,bs,reply,after,eq,_,stable⟩
  refine ⟨parts,flat,len,size,seals,n,packet,short,unused,auth,
    decision_before_accept done yes (decision_of_probe honest hw done ?_ ?_)⟩
  · intro empty
    rw [empty,List.length_nil] at short
    exact Nat.not_lt_zero _ short
  · rw [eq]
    exact stable reply after

end TlsAuthentication.Foundations.Origins.SessionCut
