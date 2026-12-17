module

public import TlsAuthentication.Witness.ClientRun
import all TlsAuthentication.Witness.Progress
import all Implementation
import all Spec
import all tls.Connection
import all tls.Connection.State
import all HostComp
import all Partial

/-!
# From a checked handshake to the original deployment experiment

The setup and both connect equations give the actual four-call run, an
eligible relay, and a delivered result. Only positive mass is inferred
from one supported execution. No conditioning or changes to the law occur.
-/

namespace TlsAuthentication.Witness.Site.Handshake
open Targets Foundations Composition Experiment Spec.TlsConn
attribute [local irreducible] law key credential secret Spec.TlsConn.setup Spec.TlsConn.step

variable {issue : Issuer} {f : Direct.Front} {ω : Tape}

/-- An accepted run witnesses the original initial and final connect
equations, and the client reported all five messages, in order. -/
public theorem connects (ok : Accepted issue f ω) :
    ∃ mid last op peer next,
      Started issue ω mid ∧
      let ys := response issue (Direct.responder f) ω mid
      ys.length = 616 ∧
      exchange issue f ω mid = (next, ys, [.sign op, .finish 0 peer]) ∧
      op.sid = 0 ∧
      stepAt (spec address) (gridHost epoch ω.2) 3 (fed mid ys) .connect =
        .done (last, .ret 1) ∧
      Checked (chain issue ω.1.1).leaf peer last := by
  obtain ⟨st, mid, next, ys, op, peer, last, init, first, len, sent, sid, size, second, good⟩ := ok
  have reply : response issue (Direct.responder f) ω mid = ys :=
    congrArg (fun t => t.2.1) sent
  refine ⟨mid, last, op, peer, next, ⟨st, congrArg Prod.fst init, congrArg Prod.fst first, len⟩, ?_⟩
  dsimp only
  rw [reply]
  exact ⟨size, sent, sid, congrArg Prod.fst second, good⟩

/-- Pointwise version of the finish clause, with universal quantification
over any middle state reached by this exact first call. -/
public theorem second (ok : Accepted issue f ω) (mid : Client) (started : Started issue ω mid) :
    let ys := response issue (Direct.responder f) ω mid
    ys.length = 616 ∧ ∃ last, stepAt (spec #v[127,0,0,1]) (gridHost epoch ω.2) 3
      (Bio.appendInput (Bio.emptyOutput mid) ys) .connect = .done (last, .ret 1) ∧
      last.stage = .connected := by
  obtain ⟨m,last,_,_,_,⟨st,init,first,_⟩,len,_,_,finish,good⟩ := connects ok
  obtain ⟨s,init',first',_⟩ := started
  have same : st = s := Spec.Partial.done.inj (init.symm.trans init')
  subst s
  have mids : m = mid := congrArg Prod.fst (Spec.Partial.done.inj (first.symm.trans first'))
  subst m
  exact ⟨len,last,finish,good.1⟩

/-- The connect, drain, write, connect sequence includes the exact
request sent to the responder and the exact bytes returned by it. -/
public theorem four_calls (ok : Accepted issue f ω) :
    ∃ xs ys last op peer next,
      xs.length = 191 ∧ ys.length = 616 ∧
      (server issue (Direct.responder f)).receive (initial ω.1) 0 xs =
        (next, ys, [.sign op, .finish 0 peer]) ∧ op.sid = 0 ∧
      (spec address).run (profile issue ω.1.1).cfg (gridHost epoch ω.2)
        [.connect, .bioRead 65535, .bioWrite ys, .connect] =
          .done ([.ret (-1), .retBytes xs.length xs, .ret ys.length, .ret 1], last.events) ∧
      Checked (chain issue ω.1.1).leaf peer last := by
  obtain ⟨mid,last,op,peer,next,⟨st,init,first,len⟩,size,sent,sid,finish,good⟩ := connects ok
  let ys := response issue (Direct.responder f) ω mid
  refine ⟨mid.transport.output, ys, last, op, peer, next, len, size, sent, sid,
    run_iff.mpr ⟨st, last, init, ?_, rfl⟩, good⟩
  have read := Bio.drain address (gridHost epoch ω.2) 1 mid
    (by intro eq; rw [eq] at len; contradiction) (by omega)
  have write := Bio.feed address (gridHost epoch ω.2) 2 (Bio.emptyOutput mid) ys
  exact .cons first (.cons read (.cons write (.cons finish .nil)))

public abbrev widths := relayWidths 248 274 616

@[expose] public def program (derive : Issuance.Derive) (f : Direct.Front) :=
  relay (Example.issuer derive) (Direct.responder f) widths
    (public_bound _ (Example.widths derive) 616)
    (show 191 ≤ 8192 by decide) (show 616 ≤ 8192 by decide)

/-- The relay is the deployed network program evaluated by the original
circuit interpreter, with one service input and one complete reply. -/
public theorem delivered {derive : Issuance.Derive}
    (apart : ∀ s, Spec.Ed25519.publicKey s ≠ Spec.Ed25519.publicKey (derive s))
    (hw : law.support ω) (ok : Accepted (Example.issuer derive) f ω) :
    Raw (deployment (Example.issuer derive) (Direct.responder f)) (program derive f) ω := by
  obtain ⟨xs, ys, last, op, peer, next, len, size, sent, sid, run, _⟩ := four_calls ok
  let site := Example.issuer derive
  let srv := server site (Direct.responder f)
  let p := profile site ω.1.1
  have pub : (Circuit.initialBits p).length = widths.publicBits :=
    profile_width site (Direct.inventory (Example.ca apart)) (Example.widths derive) 616 _
      ((support ω).mp hw).1.1
  have hx : 2 ≤ widths.hello ∧ widths.hello ≤ 8192 := by
    exact (by decide : 2 ≤ 191 ∧ 191 ≤ 8192)
  have hy : 2 ≤ widths.reply ∧ widths.reply ≤ 8192 := by
    exact (by decide : 2 ≤ 616 ∧ 616 ≤ 8192)
  have reply : (srv.receive (initial ω.1) 0 xs).2.1 = ys := congrArg (fun z => z.2.1) sent
  obtain ⟨world, branch⟩ := Site.four_branch srv (initial ω.1) p widths xs pub len hx
    (by rw [reply]; exact size) hy
  rw [reply] at branch
  let view : Observation := ⟨Relay.normalLog xs ys (.ret ys.length) (.ret 1), world, last.events⟩
  refine ⟨view, execute_iff.mpr ⟨branch, run⟩, ?_, ?_⟩
  · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_singleton_self _)))
  · exact Relay.delivered srv (initial ω.1) next widths p xs ys op peer
      (.ret ys.length) (.ret 1) view pub len size hx hy sent sid rfl

private theorem le_sum {n : Nat} {xs : List Nat} (h : n ∈ xs) : n ≤ xs.sum := by
  induction xs with
  | nil => contradiction
  | cons y ys ih =>
    rw [List.sum_cons]
    rcases List.mem_cons.mp h with rfl | mem
    · omega
    · have := ih mem; omega

private theorem positive {Ω : Type} (d : Law Ω) (P : Ω → Prop)
    (x : Ω) (hw : d.support x) (hx : P x) : 0 < d.probability P := by
  classical
  obtain ⟨k,mem,hk⟩ := hw
  have pos : 0 < d.mass P := by
    unfold Law.mass
    have h : k ∈ (d.weights.map fun z => if P z.1 then z.2 else 0) :=
      List.mem_map.mpr ⟨(x,k),mem,ite_eq_left hx⟩
    exact Nat.lt_of_lt_of_le hk (le_sum h)
  exact Rat.mul_pos (Rat.natCast_pos.mpr pos) (Rat.inv_pos.mpr d.total_pos)

public theorem positive_delivery {derive : Issuance.Derive}
    (apart : ∀ s, Spec.Ed25519.publicKey s ≠ Spec.Ed25519.publicKey (derive s))
    (hw : law.support ω) (ok : Accepted (Example.issuer derive) f ω) :
    0 < law.probability
      (Raw (deployment (Example.issuer derive) (Direct.responder f)) (program derive f)) :=
  positive law _ ω hw (delivered apart hw ok)

end TlsAuthentication.Witness.Site.Handshake
