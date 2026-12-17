module

public import TlsAuthentication.Witness.Relay
public import TlsAuthentication.Witness.Site

/-!
# The concrete five-round relay on the reference client

Only the first two client replies and local server output shape are premises
of the pointwise result. The compiled plan determines all subsequent calls.
The quantitative premise counts successful four-call logs, with no private
delivery test and no conditioning on the reference client terminating.
-/

namespace TlsAuthentication.Witness.Site
open Targets Foundations Composition Experiment Spec.TlsConn

/-- On the selected request the responder either stays silent or emits a
single signed flight. The size is the actual wire length of the reply. -/
@[expose] public def ReplyShape (issue : Issuer) (r : Responder) (w : Relay.Widths)
    (ω : Tape) (xs : Bytes) : Prop :=
  (∃ next, receive issue r (initial ω.1) 0 xs = (next, [], [])) ∨
  ∃ next ys op peer, receive issue r (initial ω.1) 0 xs =
    (next, ys, [.sign op, .finish 0 peer]) ∧ op.sid = 0 ∧ ys.length = w.reply

/-- No constraint on the tail of the log. Both the empty-BIO case and a
silent responder are allowed on every tape. -/
@[expose] public def Opening (issue : Issuer) (r : Responder) (w : Relay.Widths)
    (ω : Tape) (log : List (Call × Result)) : Prop :=
  ∃ tail,
    log = (.connect, .ret (-1)) :: (.bioRead 65535, .retBytes (-1) []) :: tail ∨
    ∃ xs : Bytes, log = (.connect, .ret (-1)) ::
      (.bioRead 65535, .retBytes xs.length xs) :: tail ∧
      xs.length = w.hello ∧ ReplyShape issue r w ω xs

/-- The success test reads only public call results. -/
@[expose] public def FourCalls (log : List (Call × Result)) : Prop :=
  ∃ xs ys wr, log = Relay.normalLog xs ys wr (.ret 1)

private theorem after_drain {S : Type} (srv : Server S) (s : S) (p : PublicInput)
    (w : Relay.Widths) (dr : Result) (tail : List (Call × Result)) (world : World)
    (b : Branch ((compile srv (Circuit.run p (Relay.program w) (Circuit.initialBits p))
      s []).plan []) ((.connect, .ret (-1)) :: (.bioRead 65535, dr) :: tail) world) :
    Branch ((compile srv (Circuit.run p [Relay.send w, Relay.feed w, Relay.connect]
      (Relay.drainedBits p dr)) s []).plan []) tail world := by
  rw [Relay.start, compile, Schedule.plan] at b
  cases b with
  | ask b =>
    dsimp only at b
    rw [ite_eq_right (by decide), compile, Schedule.plan] at b
    cases b with
    | ask b =>
      dsimp only at b
      rw [ite_eq_right (by simp [Command.call])] at b
      exact b

private theorem after_feed {S : Type} (srv : Server S) (s : S)
    (ys : Bytes) (entries : History) (tail : List (Call × Result)) (world : World)
    (b : Branch ((compile srv (.client (.feed ys) fun _ =>
      .client .connect fun _ => .stop) s entries).plan []) tail world) :
    ∃ wr last, tail = [(.bioWrite ys, wr), (.connect, last)] := by
  rw [compile, Schedule.plan] at b
  cases b with
  | @ask _ _ wr _ _ b =>
    dsimp only at b
    rw [ite_eq_right (by simp [Command.call]), compile, Schedule.plan] at b
    cases b with
    | @ask _ _ last _ _ b =>
      refine ⟨wr, last, ?_⟩
      dsimp only at b
      split at b
      · cases b; rfl
      · rw [compile, Schedule.plan] at b
        cases b; rfl


private theorem four_iff (xs ys : Bytes) (wr last : Result) :
    ((Call.connect, Result.ret 1) ∈ Relay.normalLog xs ys wr last) ↔
      FourCalls (Relay.normalLog xs ys wr last) := by
  have no : Result.ret 1 ≠ Result.ret (-1) := by decide
  constructor
  · intro h
    have eq : Result.ret 1 = last := by
      simpa [Relay.normalLog, no] using h
    exact ⟨xs, ys, wr, by rw [eq]⟩
  · rintro ⟨a,b,c,h⟩
    rw [h]
    simp [Relay.normalLog]

private theorem two_iff (dr : Result) :
    ((Call.connect, Result.ret 1) ∈ [(.connect, .ret (-1)), (.bioRead 65535, dr)]) ↔
      FourCalls [(.connect, .ret (-1)), (.bioRead 65535, dr)] := by
  have no : Result.ret 1 ≠ Result.ret (-1) := by decide
  simp [FourCalls, Relay.normalLog, no]

private theorem stopped {tail : List (Call × Result)} {world : World}
    (b : Branch (.stop none) tail world) : tail = [] := by cases b; rfl

/-- Every branch after the two opening responses is determined by the circuit,
including the actual bytes sent to the client and the absence of extra calls.
The two final return values on a four-call branch remain unrestricted. -/
public theorem branch_delivery (issue : Issuer) (r : Responder) (w : Relay.Widths)
    (ω : Tape) (view : Observation)
    (pub : (Circuit.initialBits (profile issue ω.1.1)).length = w.publicBits)
    (hx : 2 ≤ w.hello ∧ w.hello ≤ 8192) (hy : 2 ≤ w.reply ∧ w.reply ≤ 8192)
    (opening : Opening issue r w ω view.log)
    (b : Branch ((compile (server issue r)
      (Circuit.run (profile issue ω.1.1) (Relay.program w)
        (Circuit.initialBits (profile issue ω.1.1))) (initial ω.1) []).plan [])
        view.log view.world) :
    Delivered (history (server issue r) (Circuit.run (profile issue ω.1.1) (Relay.program w)
      (Circuit.initialBits (profile issue ω.1.1))) (initial ω.1) view.log) view ∧
      (((Call.connect, Result.ret 1) ∈ view.log) ↔ FourCalls view.log) := by
  let p := profile issue ω.1.1
  let srv := server issue r
  let s := initial ω.1
  obtain ⟨tail, h | ⟨xs, h, cx, ans⟩⟩ := opening
  · rw [h] at b
    have rest := after_drain srv s p w _ tail _ b
    rw [Relay.send_empty w p pub hx.1, compile, Schedule.plan] at rest
    have empty := stopped rest
    subst tail
    exact ⟨Relay.delivered_empty srv s w p view pub hx.1 h, by rw [h]; exact two_iff _⟩
  · rw [h] at b
    have rest := after_drain srv s p w _ tail _ b
    obtain ⟨sendEq, hw⟩ := Relay.send_bytes w p xs pub cx hx.1 (by omega)
    rw [sendEq, compile] at rest
    rcases ans with ⟨next, silent⟩ | ⟨next, ys, op, peer, reply, sid, cy⟩
    · change srv.receive s 0 xs = (next, [], []) at silent
      rw [silent] at rest
      dsimp only at rest
      rw [Relay.feed_empty w p _ hw, compile, Schedule.plan] at rest
      have empty := stopped rest
      subst tail
      exact ⟨Relay.delivered_silent srv s next w p xs view pub cx hx silent h,
        by rw [h]; exact two_iff _⟩
    · change srv.receive s 0 xs = (next, ys, [.sign op, .finish 0 peer]) at reply
      rw [reply] at rest
      dsimp only at rest
      rw [Relay.feed_bytes w p _ ys hw cy hy.1 (by omega)] at rest
      obtain ⟨wr, last, rfl⟩ := after_feed srv next ys _ tail _ rest
      exact ⟨Relay.delivered srv s next w p xs ys op peer wr last view pub cx cy hx hy
        reply sid h, by rw [h]; exact four_iff xs ys wr last⟩


variable (issue : Issuer) (r : Responder) (w : Relay.Widths)
  (hp : w.publicBits ≤ 2^24) (hc : w.hello ≤ 8192) (hr : w.reply ≤ 8192)

/-- The exact reference execution for this network program and deployment. -/
@[expose] public def Completed (ω : Tape) (view : Observation) : Prop :=
  let d := deployment issue r
  Composition.execute (spec d.address)
    (d.game.sample (relay issue r w hp hc hr) ω).input = .done view

/-- Only a public width equation and local shapes for completed reference runs.
In particular there is no condition on a run that loops. -/
@[expose] public def Openings : Prop :=
  ∀ ω view, law.support ω → Completed issue r w hp hc hr ω view →
    (Circuit.initialBits (profile issue ω.1.1)).length = w.publicBits ∧
      Opening issue r w ω view.log

/-- A predicate on all tapes. Loops and nonaccepting returns contribute no mass. -/
@[expose] public def NormalSuccess (ω : Tape) : Prop :=
  ∃ view, Completed issue r w hp hc hr ω view ∧ FourCalls view.log

public theorem completed_delivery
    (cx : 2 ≤ w.hello) (cy : 2 ≤ w.reply)
    (opens : Openings issue r w hp hc hr)
    (ω : Tape) (view : Observation) (hw : law.support ω)
    (done : Completed issue r w hp hc hr ω view) :
    Delivered ((deployment issue r).game.log (relay issue r w hp hc hr) ω view) view ∧
      (((Call.connect, Result.ret 1) ∈ view.log) ↔ FourCalls view.log) := by
  obtain ⟨pub,opening⟩ := opens ω view hw done
  unfold Completed at done
  exact branch_delivery issue r w ω view pub ⟨cx,hc⟩ ⟨cy,hr⟩ opening (execute_iff.mp done).1

/-- The original mass is exactly the mass of the ordinary four-call success
event. No normalization by the probability of termination or of a reply. -/
public theorem raw_probability
    (cx : 2 ≤ w.hello) (cy : 2 ≤ w.reply)
    (opens : Openings issue r w hp hc hr) :
    law.probability (Raw (deployment issue r) (relay issue r w hp hc hr)) =
      law.probability (NormalSuccess issue r w hp hc hr) := by
  apply law.probability_congr
  intro ω hw
  constructor
  · rintro ⟨view, done, yes, _⟩
    exact ⟨view, done, (completed_delivery issue r w hp hc hr cx cy opens ω view hw done).2.mp yes⟩
  · rintro ⟨view, done, yes⟩
    obtain ⟨delivery, iff⟩ := completed_delivery issue r w hp hc hr cx cy opens ω view hw done
    exact ⟨view, done, iff.mpr yes, delivery⟩

/-- The exact liveness clause for Site.relay, conditional on the opening
shapes and a strict probability bound on the ordinary successful log. -/
public theorem interoperates
    (cx : 2 ≤ w.hello) (cy : 2 ≤ w.reply)
    (opens : Openings issue r w hp hc hr)
    (mass : minDelivery < law.probability (NormalSuccess issue r w hp hc hr)) :
    Interoperates (deployment issue r) (relay issue r w hp hc hr) minDelivery := by
  constructor
  · intro ω view hw done
    obtain ⟨⟨id,relays,_⟩,_⟩ := completed_delivery issue r w hp hc hr cx cy opens ω view hw done
    exact ⟨id,relays⟩
  · exact (raw_probability issue r w hp hc hr cx cy opens).symm ▸ mass


/-- On nonempty drains this only inspects the public reply of the actual
endpoint. There is no assumption on its private record or on the log tail. -/
@[expose] public def PublicOpenings : Prop :=
  ∀ ω view, law.support ω → Completed issue r w hp hc hr ω view →
    (Circuit.initialBits (profile issue ω.1.1)).length = w.publicBits ∧
    ∃ tail,
      view.log = (.connect, .ret (-1)) :: (.bioRead 65535, .retBytes (-1) []) :: tail ∨
      ∃ xs : Bytes, view.log = (.connect, .ret (-1)) ::
        (.bioRead 65535, .retBytes xs.length xs) :: tail ∧
        xs.length = w.hello ∧
        let ys := (receive issue r (initial ω.1) 0 xs).2.1
        ys = [] ∨ ys.length = w.reply

private theorem send_shape {S : Type} {srv : Server S} {pl : ServicePlan S}
    {s : S} {slot : Service.Slot} {draft : Service.Draft} {ys : Bytes} {entries : History}
    (send : pl.Send srv s 0 slot draft ys entries) :
    (ys = [] ∧ entries = []) ∨
      ∃ op peer, entries = [.sign op, .finish 0 peer] ∧ op.sid = 0 ∧ ys ≠ [] := by
  obtain ⟨_, _, _, _, _, exchange⟩ := send
  split at exchange
  · exact .inl exchange
  split at exchange
  · exact .inl exchange
  obtain ⟨_, _, issued⟩ := exchange
  dsimp only at issued
  split at issued
  · exact .inl issued
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, wire, log⟩ := issued
  refine .inr ⟨_, _, log, rfl, ?_⟩
  rw [wire]
  simp [Service.clear, plain]

/-- The one-slot plan can only buffer or issue. On issue, the mandatory
plaintext record header separates a signed flight from a silent return. -/
public theorem reply_shape_of_honest
    (honest : HonestServer (deployment issue r).game (plan issue r))
    (ω : Tape) (xs : Bytes)
    (width : let ys := (receive issue r (initial ω.1) 0 xs).2.1
             ys = [] ∨ ys.length = w.reply) :
    ReplyShape issue r w ω xs := by
  let s := initial ω.1
  let slot : Service.Slot := {s.slot with pending := s.slot.pending ++ xs}
  obtain ⟨next,ys,entries,eq⟩ : ∃ next ys entries,
      receive issue r s 0 xs = (next,ys,entries) :=
    ⟨_, _, _, (show receive issue r s 0 xs = _ from rfl)⟩
  change (receive issue r s 0 xs).2.1 = [] ∨ (receive issue r s 0 xs).2.1.length = w.reply at width
  rw [eq] at width
  have step := honest.transition s 0 xs next ys entries eq
  rw [ServicePlan.Step, ite_eq_left ⟨Nat.zero_lt_succ _, rfl⟩] at step
  obtain ⟨_, _, _, _, _, action⟩ := step
  simp only [plan, ↓reduceIte] at action
  cases hs : r.select (profile issue s.seed) slot with
  | none =>
    rw [hs] at action
    exact .inl ⟨next, by rw [← action.1, ← action.2.1]; exact eq⟩
  | some draft =>
    rw [hs] at action
    rcases send_shape action.2 with ⟨rfl,rfl⟩ | ⟨op,peer,rfl,sid,ne⟩
    · exact .inl ⟨next, eq⟩
    · exact .inr ⟨next,ys,op,peer,eq,sid,width.resolve_left ne⟩

public theorem openings_of_honest
    (honest : HonestServer (deployment issue r).game (plan issue r))
    (opens : PublicOpenings issue r w hp hc hr) :
    Openings issue r w hp hc hr := by
  intro ω view hw done
  obtain ⟨pub,tail,shape⟩ := opens ω view hw done
  refine ⟨pub, tail, ?_⟩
  rcases shape with h | ⟨xs,log,len,width⟩
  · exact .inl h
  · exact .inr ⟨xs,log,len,reply_shape_of_honest issue r w honest ω xs width⟩

/-- With the existing server obligation, all remaining delivery-specific
premises concern public replies and the unconditioned reference success mass. -/
public theorem interoperates_of_honest
    (cx : 2 ≤ w.hello) (cy : 2 ≤ w.reply)
    (honest : HonestServer (deployment issue r).game (plan issue r))
    (opens : PublicOpenings issue r w hp hc hr)
    (mass : minDelivery < law.probability (NormalSuccess issue r w hp hc hr)) :
    Interoperates (deployment issue r) (relay issue r w hp hc hr) minDelivery :=
  interoperates issue r w hp hc hr cx cy
    (openings_of_honest issue r w hp hc hr honest opens) mass

end TlsAuthentication.Witness.Site
