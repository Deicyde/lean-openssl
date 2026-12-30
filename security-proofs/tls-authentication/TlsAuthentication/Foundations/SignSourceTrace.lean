module

public import TlsAuthentication.Foundations.SignSourceDispatch

/-!
# Align the actual network registers with the chronological signing queries

The alignment uses TLS server transitions only to preserve credentials and
the public directory. It requires no restriction on commands, aliases,
reply lengths, or positions of disclosures relative to service requests.
-/

namespace TlsAuthentication.Foundations.Signatures.Order.Source
open Targets Targets.Recorder Circuit Composition Experiment Spec.TlsConn

variable {Ω S A : Type} {g : Game Ω S A} {plan : ServicePlan S} {p : PublicInput}
  {srv : Server S} {s₀ : S} {d : Deployment Ω S} {a : d.Attacker} {ω : Ω}

public inductive Step (srv : Server S) (plan : ServicePlan S) (p : PublicInput)
    (s₀ : S) (r : Round) (f : Frame S) : Row → Prop where
  | client (tag : control r f.past < 5) :
      Step srv plan p s₀ r f skip
  | reveal (g : Grant) (tag : control r f.past = 6)
      (found : p.directory[index r f.past]? = some g) :
      Step srv plan p s₀ r f (disclose p g.key (srv.credential s₀ g.key))
  | server (tag : control r f.past = 5) :
      Step srv plan p s₀ r f
        (question srv plan f.state (index r f.past) (packet r f.past),
          response (srv.receive f.state (index r f.past) (packet r f.past)).2.2)

public inductive Tracks (srv : Server S) (plan : ServicePlan S) (p : PublicInput)
    (s₀ : S) : Program → List (Frame S) → List Row → Prop where
  | nil {rs} : Tracks srv plan p s₀ rs [] []
  | cons {r f row rs fs xs}
      (here : Step srv plan p s₀ r f row) (more : Tracks srv plan p s₀ rs fs xs) :
      Tracks srv plan p s₀ (r :: rs) (f :: fs) (row :: xs)

public theorem tracks (honest : HonestServer g plan) (sc : Script) (s : S)
    (log : List (Call × Result)) (rs : Program) (past : Bits)
    (runEq : run p rs past = sc) (profile : plan.profile s = p)
    (cred : g.server.credential s = g.server.credential s₀) :
    Tracks g.server plan p s₀ rs (frames g.server sc s log past)
      (rows g.server plan sc s log) := by
  induction sc generalizing s log rs past with
  | stop =>
    rw [frames,rows]
    exact .nil
  | client cmd next ih =>
    cases rs with
    | nil => rw [run] at runEq; contradiction
    | cons r rs =>
      obtain ⟨tag,cont⟩ := client_run runEq
      cases log with
      | nil =>
        rw [frames,rows]
        exact .nil
      | cons pair tail =>
        obtain ⟨call,result⟩ := pair
        rw [frames,rows]
        split
        · exact .cons (.client tag) .nil
        · exact .cons (.client tag) (ih result s tail rs _ (cont _) profile cred)
  | corrupt k next ih =>
    cases rs with
    | nil => rw [run] at runEq; contradiction
    | cons r rs =>
      obtain ⟨tag,⟨entry,lookup,rfl⟩,cont⟩ := corrupt_run runEq
      rw [frames,rows,profile,cred]
      exact .cons (.reveal entry tag lookup) (ih _ s log rs _ (cont _) profile cred)
  | server id bs next ih =>
    cases rs with
    | nil => rw [run] at runEq; contradiction
    | cons r rs =>
      obtain ⟨tag,rfl,rfl,cont⟩ := server_run runEq
      obtain ⟨mid,reply,entries,recv⟩ : ∃ mid reply entries,
          g.server.receive s (index r past) (packet r past) = (mid,reply,entries) :=
        ⟨_,_,_,rfl⟩
      have keep : plan.profile mid = p ∧ g.server.credential mid = g.server.credential s₀ := by
        have step := honest.transition _ _ _ _ _ _ recv
        unfold ServicePlan.Step at step
        split at step
        · exact ⟨step.1.trans profile,step.2.1.trans cred⟩
        · rw [step.1]
          exact ⟨profile,cred⟩
      have current := Step.server (srv := g.server) (plan := plan) (p := p)
        (s₀ := s₀) (r := r) (f := ⟨past,s⟩) tag
      dsimp only at current
      rw [recv] at current
      rw [frames,rows,recv]
      exact .cons current (ih reply mid log rs _ (cont _) keep.1 keep.2)

@[expose] public def positions (d : Deployment Ω S) (a : d.Attacker)
    (ω : Ω) (x : Observation) :=
  frames d.server (d.game.script a ω) (d.initial ω) x.log (initialBits (d.publicInput ω))

public theorem tracks_actual (honest : HonestServer d.game plan) (hw : d.law.support ω)
    (a : d.Attacker) (x : Observation) :
    Tracks d.server plan (d.publicInput ω) (d.initial ω) a.val
      (positions d a ω x) (actualRows d plan a ω x) :=
  tracks honest _ _ _ _ _ rfl (honest.initial ω hw).1 rfl

public theorem Tracks.length {rs : Program} {fs : List (Frame S)} {xs : List Row}
    (h : Tracks srv plan p s₀ rs fs xs) : fs.length = xs.length := by
  induction h with
  | nil => rfl
  | cons _ _ ih => exact congrArg Nat.succ ih

public theorem Tracks.read {rs : Program} {fs : List (Frame S)} {xs : List Row}
    (h : Tracks srv plan p s₀ rs fs xs) {i : Nat} {r : Round} {f : Frame S}
    (round : rs[i]? = some r) (frame : fs[i]? = some f) :
    ∃ row, xs[i]? = some row ∧ Step srv plan p s₀ r f row := by
  induction h generalizing i with
  | nil => simp at frame
  | cons here _ ih =>
    cases i with
    | zero =>
      cases frame
      cases round
      exact ⟨_,rfl,here⟩
    | succ i => exact ih round frame

end TlsAuthentication.Foundations.Signatures.Order.Source
