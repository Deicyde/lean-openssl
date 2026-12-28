module

public import TlsAuthentication.Foundations.SignatureResidual
public import TlsAuthentication.Foundations.SignOrderAdaptive
public import TlsAuthentication.Foundations.OriginsSigning

/-!
# Reading a prefix of the server log through the public signing interface

The public replay only names a directory entry and a recorded service
operation. Its reply is taken from the service log. The actual signing
call and its secret are recovered by server provenance. Oracle state,
including both history projections, is reconstructed below.
-/

namespace TlsAuthentication.Foundations.Signatures
open Targets Composition Experiment Circuit

variable {Ω S : Type} {d : Deployment Ω S} {plan : ServicePlan S}
  {en : Enrollment Ω} {q : Resources} {r : Recorder} {a : d.Attacker} {ω : Ω}

public inductive Answer (srv : Server S) (s : S) (pub : PublicInput)
    (h : History) (coins : Nat → Bytes) (slots : Nat) (i : Nat) (m : Oracle.Move) :
    Nat → Bits → Prop where
  | idle (skip : m.tag = 7) : Answer srv s pub h coins slots i m i [false]
  | reveal (g : Grant) (sk : Bytes) (lookup : pub.directory[m.index]? = some g)
      (cred : srv.credential s g.key = some sk) (tag : m.tag = 6)
      (logged : Entry.corrupt g.key ∈ h) :
      Answer srv s pub h coins slots i m i (true :: octets sk)
  | sign (g : Grant) (op : Signing) (lookup : pub.directory[m.index]? = some g)
      (key : g.key = op.key) (alg : scheme m.tag = some op.algorithm)
      (input : m.left = op.input) (logged : Entry.sign op ∈ h)
      (within : i < slots) (tape : coins i = op.coins) :
      Answer srv s pub h coins slots i m (i+1) (true :: octets op.output)
  | failed (k : Nat) (failure : ∀ st : State, st.count = i →
      query srv s pub coins slots st m = ({st with count := k},[false])) :
      Answer srv s pub h coins slots i m k [false]

private theorem skip_query {srv : Server S} {s : S} {pub : PublicInput}
    {coins : Nat → Bytes} {slots : Nat} {st : State} {m : Oracle.Move}
    (skip : m.tag = 7) : query srv s pub coins slots st m = (st,[false]) := by
  unfold query
  cases pub.directory[m.index]? with
  | none => rfl
  | some g =>
    cases cred : srv.credential s g.key <;> simp [skip,scheme,cred]

public theorem Answer.execute {srv : Server S} {s : S} {pub : PublicInput}
    {h : History} {coins : Nat → Bytes} {i j : Nat} {m : Oracle.Move}
    {reply : Bits} {st : State}
    (observed : Answer srv s pub h coins plan.slots i m j reply)
    (provenance : ∀ op, Entry.sign op ∈ h → Origins.Performed srv plan s op)
    (count : st.count = i) (mirror : Mirrors h st) :
    ∃ next, query srv s pub coins plan.slots st m = (next,reply) ∧
      next.count = j ∧ Mirrors h next := by
  cases observed with
  | idle skip => exact ⟨st,skip_query skip,count,mirror⟩
  | failed k failure => exact ⟨_,failure st count,rfl,mirror⟩
  | reveal g sk lookup cred tag logged =>
    refine ⟨{st with revealed := g.key :: st.revealed},?_,count,?_,mirror.2⟩
    · simp [query,lookup,cred,tag]
    · intro k mem
      rcases List.mem_cons.mp mem with rfl | old
      · exact logged
      · exact mirror.1 k old
  | sign g op lookup key alg input logged within tape =>
    obtain ⟨_,_,sk,cred,signed⟩ := provenance op logged
    have notReveal : m.tag ≠ 6 := by
      intro eq
      rw [eq] at alg
      cases alg
    refine ⟨{st with count := i+1, signed := (op.key,op.input) :: st.signed},
      ?_,rfl,mirror.1,?_⟩
    · simp [query,lookup,key,cred,notReveal,alg,count,Nat.not_le.mpr within,input,tape,signed]
    · intro pair mem
      rcases List.mem_cons.mp mem with rfl | old
      · exact ⟨op,logged,rfl,rfl⟩
      · exact mirror.2 pair old

/-- Only wire-level inputs, replies and the number of consumed blocks
are passed to the next instruction. -/
public inductive Dialogue (srv : Server S) (s : S) (pub : PublicInput)
    (h : History) (coins : Nat → Bytes) (slots : Nat) :
    Nat → Bits → List Oracle.Instruction → Bits → Prop where
  | nil (i : Nat) (past : Bits) : Dialogue srv s pub h coins slots i past [] past
  | cons {i j : Nat} {past reply final : Bits} {u : Oracle.Instruction}
      {later : List Oracle.Instruction}
      (read : Answer srv s pub h coins slots i (Oracle.eval u past) j reply)
      (rest : Dialogue srv s pub h coins slots j (past ++ reply) later final) :
      Dialogue srv s pub h coins slots i past (u :: later) final

public theorem Dialogue.run {srv : Server S} {s : S} {pub : PublicInput}
    {h : History} {coins : Nat → Bytes} {i : Nat} {past final : Bits}
    {us : List Oracle.Instruction} {st : State}
    (log : Dialogue srv s pub h coins plan.slots i past us final)
    (provenance : ∀ op, Entry.sign op ∈ h → Origins.Performed srv plan s op)
    (count : st.count = i) (mirror : Mirrors h st) (endMove : Oracle.Instruction) :
    ∃ out, Oracle.run ⟨us,endMove⟩ past (query srv s pub coins plan.slots) st =
      (out,Oracle.eval endMove final) ∧ Mirrors h out := by
  induction log generalizing st with
  | nil => exact ⟨st,rfl,mirror⟩
  | @cons i j past reply final u later read rest ih =>
    obtain ⟨next,eq,k,safe⟩ := read.execute provenance count mirror
    obtain ⟨out,run,ok⟩ := ih k safe
    refine ⟨out,?_,ok⟩
    simpa only [Oracle.run,List.foldl_cons,eq] using run

public theorem dialogue_win (env : Conditional.Environment d plan en q)
    (hw : d.law.support ω) {v : Observation} {last : Spec.TlsConn.State}
    {t : Trace} {b : Wire} {w : Flight} {player : Oracle.Player} {xs : List Bytes} {bits : Bits}
    (cap : Captured r d.address (d.game.sample a ω) v last t b w)
    (fresh : Fresh (d.publicInput ω) (d.game.log a ω v))
    (allowed : (d.publicInput ω).Allows (d.publicInput ω).cfg.host w.key)
    (new : ¬ Prior (d.game.log a ω v) w)
    (read : Dialogue d.server (d.initial ω) (d.publicInput ω) (d.game.log a ω v)
      (fun j => xs[j]?.getD []) plan.slots 0 (initialBits (d.publicInput ω)) player.queries bits)
    (copied : Copies (d.publicInput ω) w (Oracle.eval player.final bits)) :
    WithTape d plan player ω xs := by
  have start : Mirrors (d.game.log a ω v) {} :=
    ⟨fun _ h => (List.not_mem_nil h).elim, fun _ h => (List.not_mem_nil h).elim⟩
  obtain ⟨out,run,revealed,signed⟩ := read.run
    (fun op h => (Origins.signed_origin env.server a hw v h).1) rfl start player.final
  obtain ⟨_,_,_,_,_,entry,alg,found,key,schemeOK,valid⟩ := copies_verified cap copied
  unfold WithTape Win
  dsimp only
  change Oracle.run player _ _ _ = _ at run
  rw [run]
  refine ⟨entry,alg,found,schemeOK,?_,?_,valid⟩
  · rw [key]
    exact fun mem => fresh _ allowed (revealed _ mem)
  · dsimp only
    rw [key,copied.2.1]
    intro old
    obtain ⟨op,mem,k,m⟩ := signed _ old
    exact new ⟨op,mem,k,m⟩

/-- A scheduler is fixed before the original tape is read. The circuit
is fixed even before enrollment. It must implement the public dialogue
and copy a parsed payload only on supported, selected captures. -/
@[expose] public def LoggedPlayer (d : Deployment Ω S) (plan : ServicePlan S) (en : Enrollment Ω)
    (q : Resources) (r : Recorder) (a : d.Attacker) (z : Advice d) : Prop :=
  ∃ (select : Bytes → List (Nat × Bytes) → Option Nat) (player : Oracle.Player),
    Oracle.Eligible (q.limits d.limits.rounds) player ∧
    ∀ ω, d.law.support ω → Cell d plan r q a z ω →
    ∀ v, execute (Spec.TlsConn.spec d.address) (d.game.sample a ω).input = .done v →
    ∀ last t b w, Captured r d.address (d.game.sample a ω) v last t b w →
      (d.publicInput ω).Allows (d.publicInput ω).cfg.host w.key →
      ¬ Prior (d.game.log a ω v) w →
      let xs := (scheduledOrder plan.slots en.signWidth (select (en.seed ω))).apply
        (signingTapes d plan ω)
      ∃ bits, Dialogue d.server (d.initial ω) (d.publicInput ω) (d.game.log a ω v)
        (fun j => xs[j]?.getD []) plan.slots 0 (initialBits (d.publicInput ω)) player.queries bits ∧
          Copies (d.publicInput ω) w (Oracle.eval player.final bits)

public theorem LoggedPlayer.covers (env : Conditional.Environment d plan en q)
    {z : Advice d} (build : LoggedPlayer d plan en q r a z) : Covers d plan en q r a z := by
  obtain ⟨select,p,size,run⟩ := build
  refine ⟨fun seed => scheduledOrder _ _ (select seed),p,size,?_⟩
  intro ω hw hit
  obtain ⟨v,done,_,fresh,last,t,b,w,cap,allowed,new⟩ := hit.2.2
  obtain ⟨bits,read,copy⟩ := run ω hw hit v done last t b w cap allowed new
  exact dialogue_win env hw cap fresh allowed new read copy

end TlsAuthentication.Foundations.Signatures
