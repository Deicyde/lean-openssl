module

public import TlsAuthentication.Witness.Bio
public import TlsAuthentication.Witness.Widths
public import TlsAuthentication.Witness.Interoperation
import all Spec
import all tls.Connection
import all tls.Connection.State
import all HostComp
import all Partial

/-!
# From two local connect results to delivered reference success

The endpoint obligations below concern the original setup and two connect
calls. We prove the intervening BIO steps, run the actual circuit on their
replies and count over the entire law, including the reserved server random.
-/

namespace TlsAuthentication.Witness.Site
open Targets Foundations Composition Experiment Spec.TlsConn Spec.TlsClient
attribute [local irreducible] law bytes key credential secret
  Spec.TlsConn.step Spec.TlsConn.setup

/-- A genuine 32-byte server prefix. The prescribed responder refuses to
use the random reserved by TLS for HelloRetryRequest. -/
@[expose] public def Reserved (ω : Tape) : Prop :=
  ω.1.2.take 32 = helloRetryRequestRandom.toList

public theorem reserved_probability : law.probability Reserved = 1 / 2^256 := by
  let P := fun x : Bytes => x = helloRetryRequestRandom.toList
  have left := tensor_left privateLaw (bytes (65*256)) (fun x => P (x.2.take 32))
  have right := tensor_right (bytes 64) (bytes 96) (fun x => P (x.take 32))
  have exact32 := (bytes_uniform 32).2 helloRetryRequestRandom.toList Vector.length_toList
  have eq : law.probability Reserved = (bytes 32).probability P := by
    unfold law
    exact left.trans (right.trans (take_probability 32 64 P))
  rw [eq]
  apply Rat.le_antisymm
  · apply Rat.le_of_mul_le_mul_right _ (Rat.pow_pos (by decide : (0:Rat) < 256) (n := 32))
    change (bytes 32).probability (fun x => id x = helloRetryRequestRandom.toList) *
      (256:Rat)^32 ≤ _
    rw [exact32]
    decide +kernel
  · apply Rat.le_of_mul_le_mul_right _ (Rat.pow_pos (by decide : (0:Rat) < 256) (n := 32))
    change _ ≤ (bytes 32).probability (fun x => id x = helloRetryRequestRandom.toList) *
      (256:Rat)^32
    rw [exact32]
    decide +kernel

/-- No reference to delivery or acceptance. A pointwise result off this one
sentinel gives a strictly stronger mass than the deployment threshold. -/
public theorem ordinary_mass (P : Tape → Prop)
    (good : ∀ ω, law.support ω → ¬ Reserved ω → P ω) :
    minDelivery < law.probability P := by
  have bound := law.probability_le_add (P := fun _ => True) (Q := P) (Bad := Reserved)
    (fun ω hw ok _ => good ω hw ok)
  rw [law.probability_true, reserved_probability] at bound
  apply Rat.lt_iff_le_and_not_ge.mpr
  have nh : ¬ law.probability P ≤ minDelivery := by
    intro le
    exact (Rat.not_lt.mpr (Rat.le_trans bound (Rat.add_le_add_right.mpr le)))
      (by unfold minDelivery; decide +kernel)
  exact ⟨Rat.le_total.resolve_left nh, nh⟩

/-- Only the local results of setup and the first connect, before any
server receives a byte. The output size is the serialized ClientHello. -/
@[expose] public def Started (issue : Issuer) (ω : Tape) (s : Spec.TlsConn.State) : Prop :=
  let i := spec #v[127,0,0,1]
  let host := gridHost epoch ω.2
  ∃ start, (i.setup (profile issue ω.1.1).cfg).run.run (host 0) = .done start ∧
    stepAt i host 0 start .connect = .done (s, .ret (-1)) ∧ s.transport.output.length = 191

@[expose] public def response (issue : Issuer) (r : Responder) (ω : Tape)
    (s : Spec.TlsConn.State) : Bytes :=
  (receive issue r (initial ω.1) 0 s.transport.output).2.1

/-- A sufficient functional correctness target for the direct-flight route.
No reference to scripts, a run log, a coverage certificate, or probability.
The last field still requires the real client to accept the server bytes. -/
public structure LocalInterop (issue : Issuer) (r : Responder) (width : Nat) : Prop where
  start : ∀ ω, law.support ω → ∃ s, Started issue ω s
  lengths : ∀ ω, law.support ω → ∀ s, Started issue ω s →
    response issue r ω s = [] ∨ (response issue r ω s).length = width
  finish : ∀ ω, law.support ω → ¬ Reserved ω → ∀ s, Started issue ω s →
    let ys := response issue r ω s
    ys ≠ [] ∧ ∃ last,
      stepAt (spec #v[127,0,0,1]) (gridHost epoch ω.2) 3
        (Bio.appendInput (Bio.emptyOutput s) ys) .connect = .done (last, .ret 1)

private theorem four_branch {S : Type} (srv : Server S) (s : S) (p : PublicInput)
    (w : Relay.Widths) (xs : Bytes)
    (pub : (Circuit.initialBits p).length = w.publicBits)
    (cx : xs.length = w.hello) (hx : 2 ≤ w.hello ∧ w.hello ≤ 8192)
    (cy : (srv.receive s 0 xs).2.1.length = w.reply)
    (hy : 2 ≤ w.reply ∧ w.reply ≤ 8192) :
    let ys := (srv.receive s 0 xs).2.1
    ∃ world, Branch ((compile srv (Circuit.run p (Relay.program w)
      (Circuit.initialBits p)) s []).plan [])
        (Relay.normalLog xs ys (.ret ys.length) (.ret 1)) world := by
  dsimp only
  refine ⟨some (sends (srv.receive s 0 xs).2.2), ?_⟩
  rw [Relay.start, compile, Schedule.plan]
  apply Branch.ask
  rw [ite_eq_right (by decide), compile, Schedule.plan]
  apply Branch.ask
  rw [ite_eq_right (by simp [Command.call])]
  obtain ⟨send, pos⟩ := Relay.send_bytes w p xs pub cx hx.1 (by omega)
  unfold Relay.drainedBits at send pos
  rw [send, compile]
  dsimp only
  rw [Relay.feed_bytes w p _ _ pos cy hy.1 (by omega), compile, Schedule.plan]
  apply Branch.ask
  rw [ite_eq_right (by simp [Command.call]), compile, Schedule.plan]
  apply Branch.ask
  simp only [Command.call, ↓reduceIte, show sends [] = [] from rfl, List.nil_append, List.append_nil]
  exact Branch.stop

private theorem peel {i : Spec.Implementation Config Call Result Event}
    {host : Spec.Host} {k : Nat} {st last : i.State} {q : Call} {r : Result}
    {qs : List Call} {rs : List Result}
    (h : Plays i host k st (q :: qs) (r :: rs) last) :
    ∃ next, stepAt i host k st q = .done (next, r) ∧ Plays i host (k+1) next qs rs last := by
  cases h with
  | cons step rest => exact ⟨_, step, rest⟩

private theorem first_two {S : Type} (srv : Server S) (s : S) (p : PublicInput)
    (w : Relay.Widths) (addr : Vector UInt8 4) (host : Spec.Host)
    (st mid : Spec.TlsConn.State) (log : List (Call × Result)) (world : World)
    (step : stepAt (spec addr) host 0 st .connect = .done (mid,.ret (-1)))
    (size : mid.transport.output.length = 191)
    (branch : Branch ((compile srv (Circuit.run p (Relay.program w)
      (Circuit.initialBits p)) s []).plan []) log world)
    {last : (spec addr).State}
    (plays : Plays (spec addr) host 0 st (log.map Prod.fst) (log.map Prod.snd) last) :
    ∃ tail, log = (.connect, .ret (-1)) ::
      (.bioRead 65535, .retBytes mid.transport.output.length mid.transport.output) :: tail := by
  rw [Relay.start, compile, Schedule.plan] at branch
  cases branch with
  | @ask _ _ result rest _ next =>
    simp only [List.map_cons, Command.call] at plays
    obtain ⟨_, run, more⟩ := peel plays
    rw [step] at run
    cases run
    dsimp only at next
    rw [ite_eq_right (by decide), compile, Schedule.plan] at next
    cases next with
    | ask next =>
      simp only [List.map_cons, Command.call] at more
      obtain ⟨_, drain, _⟩ := peel more
      have h := Bio.drain addr host 1 mid
        (by intro eq; rw [eq] at size; contradiction) (by omega)
      rw [h] at drain
      cases drain
      exact ⟨_, rfl⟩

variable (issue : Issuer) (r : Responder) {n m width : Nat}

public theorem public_openings (ready : LocalInterop issue r width)
    (valid : InventoryFor issue) (sizes : CertificateWidths issue n m) (hi : width ≤ 8192) :
    PublicOpenings issue r (relayWidths n m width) (public_bound issue sizes width)
      (by exact Nat.le_of_lt (show 191 < 8192 by decide)) hi := by
  intro ω view hw done
  obtain ⟨st, start, init, step, size⟩ := ready.start ω hw
  refine ⟨profile_width issue valid sizes width _ ((support ω).mp hw).1.1, ?_⟩
  obtain ⟨b, fixed⟩ := execute_iff.mp done
  obtain ⟨s, last, start', plays, _⟩ := run_iff.mp fixed
  have same : start = s := Spec.Partial.done.inj (init.symm.trans start')
  subst s
  obtain ⟨tail, eq⟩ := first_two (server issue r) (initial ω.1) (profile issue ω.1.1)
    (relayWidths n m width) #v[127,0,0,1] (gridHost epoch ω.2) start st view.log view.world
    step size b plays
  exact ⟨tail, .inr ⟨st.transport.output, eq, size, ready.lengths ω hw st ⟨start,init,step,size⟩⟩⟩

public theorem normal_of_ordinary (ready : LocalInterop issue r width)
    (valid : InventoryFor issue) (sizes : CertificateWidths issue n m)
    (lo : 2 ≤ width) (hi : width ≤ 8192) (ω : Tape) (hw : law.support ω)
    (ordinary : ¬ Reserved ω) :
    NormalSuccess issue r (relayWidths n m width) (public_bound issue sizes width)
      (by exact Nat.le_of_lt (show 191 < 8192 by decide)) hi ω := by
  obtain ⟨st, hst⟩ := ready.start ω hw
  obtain ⟨nonempty, last, finish⟩ := ready.finish ω hw ordinary st hst
  have length := (ready.lengths ω hw st hst).resolve_left nonempty
  obtain ⟨start, init, step, size⟩ := hst
  let xs := st.transport.output
  let ys := response issue r ω st
  have pub := profile_width issue valid sizes width _ ((support ω).mp hw).1.1
  obtain ⟨world, b⟩ := four_branch (server issue r) (initial ω.1) (profile issue ω.1.1)
    (relayWidths n m width) xs pub size ⟨by exact (show 2 ≤ 191 by decide),
      by exact (show 191 ≤ 8192 by decide)⟩ length ⟨lo,hi⟩
  let i := spec #v[127,0,0,1]
  let host := gridHost epoch ω.2
  refine ⟨⟨Relay.normalLog xs ys (.ret ys.length) (.ret 1), world, i.extractEvents last⟩,
    execute_iff.mpr ⟨b, run_iff.mpr ⟨start, last, init, ?_, rfl⟩⟩, xs, ys, _, rfl⟩
  have read := Bio.drain #v[127,0,0,1] host 1 st
    (by intro eq; rw [eq] at size; contradiction) (by omega)
  have write := Bio.feed #v[127,0,0,1] host 2 (Bio.emptyOutput st) ys
  exact .cons step (.cons read (.cons write (.cons finish .nil)))

end TlsAuthentication.Witness.Site
