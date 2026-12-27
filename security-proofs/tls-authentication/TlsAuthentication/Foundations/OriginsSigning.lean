module

public import TlsAuthentication.Foundations.Origins
public import TlsAuthentication.Targets
import all TlsAuthentication.Foundations.Origins

/-!
# Exact provenance of a prior signature

The adaptive signing log and the Finished log contain the same identifiers
in the same order. In particular no released signature was orphaned or
charged to a different server. The signing coins and credential are those
of the initial server, even after arbitrary intervening calls and disclosures.
-/

namespace TlsAuthentication.Foundations.Origins
open Targets Experiment Spec.TlsConn Spec.TlsClient Spec.Tlsext Service

variable {Ω S A : Type} {g : Game Ω S A} {plan : ServicePlan S} {srv : Server S}
  {s : S} {h k : History}

private def signId : Entry → Option Nat
  | .sign op => some op.sid
  | _ => none

@[expose] public def Performed (srv : Server S) (plan : ServicePlan S) (s : S)
    (op : Signing) : Prop :=
  op.sid < plan.slots ∧ op.coins = plan.signCoins s op.sid ∧
    ∃ sk, srv.credential s op.key = some sk ∧
      srv.sign sk op.algorithm op.input op.coins = some op.output

private structure Paired (srv : Server S) (plan : ServicePlan S) (s : S)
    (h : History) : Prop where
  tags : h.filterMap signId = ids h
  actual : ∀ op, Entry.sign op ∈ h → Performed srv plan s op

private theorem Paired.nil : Paired srv plan s [] :=
  ⟨rfl, fun _ mem => (List.not_mem_nil mem).elim⟩

private theorem Paired.append (a : Paired srv plan s h) (b : Paired srv plan s k) :
    Paired srv plan s (h ++ k) := by
  refine ⟨?_,?_⟩
  · rw [List.filterMap_append,a.tags,b.tags]
    exact List.filterMap_append.symm
  · intro op mem
    exact (List.mem_append.mp mem).elim (a.actual op) (b.actual op)

private theorem Paired.transfer {next : S} (a : Paired srv plan next h)
    (credential : srv.credential next = srv.credential s)
    (coins : plan.signCoins next = plan.signCoins s) :
    Paired srv plan s h := by
  refine ⟨a.tags,?_⟩
  intro op mem
  have performed := a.actual op mem
  unfold Performed at performed
  rw [credential,coins] at performed
  exact performed

private theorem paired_step {id : Nat} {packet reply : Bytes} {next : S}
    (step : plan.Step srv s id packet next reply h) :
    srv.credential next = srv.credential s ∧ plan.signCoins next = plan.signCoins s ∧
      Paired srv plan s h := by
  unfold ServicePlan.Step at step
  split at step
  · rename_i active
    obtain ⟨_,credential,_,coins,_,action⟩ := step
    refine ⟨credential,coins,?_⟩
    split at action
    · rw [action.2.1]; exact .nil
    · rw [action.2.1]; exact .nil
    · rw [action.2.2.1]; exact .nil
    obtain ⟨_,_,_,_,_,_,exchange⟩ := action
    split at exchange
    · rw [exchange.2]; exact .nil
    split at exchange
    · rw [exchange.2]; exact .nil
    obtain ⟨_,_,signed⟩ := exchange
    dsimp only at signed
    split at signed
    · rw [signed.2]; exact .nil
    rename_i output made
    obtain ⟨sk,cred,sign⟩ := Option.bind_eq_some_iff.mp made
    obtain ⟨_,_,_,_,_,_,_,_,out,_,_,_,_,_,_,_,_,_,log⟩ := signed
    rw [log]
    refine ⟨rfl,?_⟩
    intro op mem
    simp only [List.mem_cons,List.not_mem_nil,or_false,reduceCtorEq,Entry.sign.injEq] at mem
    subst op
    exact ⟨active.1,rfl,sk,cred,sign.trans (congrArg some out.symm)⟩
  · obtain ⟨rfl,_,rfl⟩ := step
    exact ⟨rfl,rfl,.nil⟩

private theorem paired_script (honest : HonestServer g plan) (program : Script)
    (s : S) (log : List (Call × Result)) :
    Paired g.server plan s (history g.server program s log) := by
  induction program generalizing s log with
  | stop => rw [history]; exact .nil
  | client cmd next ih =>
    cases log with
    | nil => rw [history]; exact .nil
    | cons pair tail =>
      obtain ⟨call,r⟩ := pair
      rw [history]
      have one : Paired g.server plan s [.client call r] := ⟨rfl,by simp⟩
      split
      · exact .nil
      split
      · exact one
      exact one.append (ih r s tail)
  | corrupt key next ih =>
    rw [history]
    have one : Paired g.server plan s [.corrupt key] := ⟨rfl,by simp⟩
    exact one.append (ih _ s log)
  | server id packet next ih =>
    obtain ⟨s',reply,entries,received⟩ :
        ∃ s' reply entries, g.server.receive s id packet = (s',reply,entries) :=
      ⟨_,_,_,rfl⟩
    have input : Paired g.server plan s [.input id packet] := ⟨rfl,by simp⟩
    have output : Paired g.server plan s [.output id reply] := ⟨rfl,by simp⟩
    obtain ⟨cred,coins,paired⟩ := paired_step (honest.transition _ _ _ _ _ _ received)
    rw [history,received]
    exact ((input.append paired).append output).append ((ih reply s' log).transfer cred coins)

private theorem unique_tag {α : Type} {f : α → Option Nat} {l : List α} {id : Nat}
    {x y : α} (unique : (l.filterMap f).Nodup)
    (left : x ∈ l) (right : y ∈ l) (hx : f x = some id) (hy : f y = some id) :
    x = y := by
  induction l with
  | nil => contradiction
  | cons z l ih =>
    have tail : (l.filterMap f).Nodup := by
      rw [List.filterMap_cons] at unique
      split at unique
      · exact unique
      · exact (List.nodup_cons.mp unique).2
    have exclude (head : f z = some id) : id ∉ l.filterMap f := by
      rw [List.filterMap_cons,head] at unique
      exact (List.nodup_cons.mp unique).1
    rcases List.mem_cons.mp left with rfl | lx <;>
      rcases List.mem_cons.mp right with rfl | ry
    · rfl
    · exact (exclude hx (List.mem_filterMap.mpr ⟨y,ry,hy⟩)).elim
    · exact (exclude hy (List.mem_filterMap.mpr ⟨x,lx,hx⟩)).elim
    · exact ih tail lx ry

/-- Evidence for one particular signing event. An unrelated signature under
the same public key is not enough. -/
public structure Signed (h : History) (op : Signing) (peer : ServerSend) (b : Wire) : Prop where
  member : Entry.sign op ∈ h
  issued : Issued h op.sid peer b
  key : op.key = peer.signingKey
  input : op.input = b.signedBytes peer.beforeFinished.suite
  output : ∃ cv, ParsedSignature b.signature.toHandshake cv ∧
    op.algorithm = cv.algorithm ∧ op.output = cv.signature.items
  verified : verifySignature op.key op.algorithm op.input op.output = true

/-- Extract the very signature in the log, its original credential and
per-slot signing tape, the complete issued flight and the initial exchange. -/
public theorem signed_origin (honest : HonestServer g plan) (a : A) {ω : Ω}
    (support : g.law.support ω) (v : Observation) {op : Signing}
    (member : Entry.sign op ∈ g.log a ω v) :
    Performed g.server plan (g.initial ω) op ∧
      ∃ peer b, Signed (g.log a ω v) op peer b ∧
        g.server.keyExchange (g.server.ephemeral (g.initial ω) op.sid)
          b.outboundClear b.inboundClear =
          some (peer.beforeFinished.offer, peer.beforeFinished.suite,
            peer.beforeFinished.sharedSecret) := by
  let hist := g.log a ω v
  have paired : Paired g.server plan (g.initial ω) hist :=
    paired_script honest (g.script a ω) _ v.log
  obtain ⟨last,safe⟩ := extend_script honest (g.initial ω) (g.script a ω) (g.initial ω)
    [] v.log (start (honest.initial ω support).2)
  have once : (hist.filterMap signId).Nodup := by rw [paired.tags]; exact safe.single
  have completed : op.sid ∈ ids hist := by
    rw [← paired.tags]
    exact List.mem_filterMap.mpr ⟨.sign op,member,rfl⟩
  obtain ⟨entry,mem,tag⟩ := List.mem_filterMap.mp completed
  cases entry <;> simp at tag
  rename_i id peer
  subst id
  obtain ⟨b,sent,exchange⟩ := safe.issued _ _ mem
  refine ⟨paired.actual op member,peer,b,?_,exchange⟩
  have copy := sent
  obtain ⟨_,_,_,_,_,pre,mid,after,actual,cv,reply,eq,_,sid,key,parsed,alg,input,output,
    verified,_⟩ := copy
  have other : Entry.sign actual ∈ hist := by
    change hist = _ at eq
    rw [eq]
    simp
  have same : op = actual := Entry.sign.inj
    (unique_tag once member other (show signId (.sign op) = some op.sid from rfl)
      (show signId (.sign actual) = some op.sid from congrArg some sid))
  subst actual
  exact ⟨member,sent,key,input,⟨cv,parsed,alg,output⟩,verified⟩

end TlsAuthentication.Foundations.Origins
