module

public import TlsAuthentication.Witness.FirstNonce
public import TlsAuthentication.Foundations.FirstNonceBound
public import TlsAuthentication.Witness.FirstConnect
import all TlsAuthentication.Witness.FirstNonce
import all TlsAuthentication.Targets.Client
import all TlsAuthentication.Targets.Game
import all Spec
import all tls.Connection
import all tls.Connection.State
import all tls.Random
import all HostComp
import all Partial

/-!
# One bound covering every recorded first ClientHello at the example site

The queried host part, public input width and comparison list are all
fixed before the trial. The network schedule and the recorder need not
be fixed. A successful capture for any of them entails the same nonce.
Only the generator game and separation of the issuer and service keys
are used for the probability bound.
-/

namespace TlsAuthentication.Witness.Site
open Targets Foundations Composition Experiment Spec.TlsConn

attribute [local irreducible] law key credential secret Rng.draw Rng.setup
  Spec.TlsConn.setup gridHost Generator.FirstRequest Game.HostUse

private theorem logged_first {r : Recorder} {s last : Spec.TlsConn.State} {i : Nat}
    {xs : List (Call × Result)} {t rest : Trace} {grid bs random : Bytes} {next : Rng}
    (log : r.Logged Handshake.address (gridHost epoch grid) i s xs last t)
    (draw : (s.rng.draw Driver.env .publicDrbg 32).run = .pure (some (random,next)))
    (first : t = .action (.draw .publicDrbg 32) bs :: rest) : random = bs := by
  induction log with
  | nil => contradiction
  | @cons i s q reply mid chunk tail last later _ _ _ _ replay _ _ ih =>
    cases chunk with
    | nil =>
      have same : s.rng = mid.rng := Option.some.inj (show some s.rng = some mid.rng from replay)
      rw [same] at draw
      exact ih draw first
    | cons action more =>
      have head := (List.cons.inj first).1
      rw [head,grid_clock] at replay
      change (Recorder.replayDraws Driver.env s.rng
        (.action (.draw .publicDrbg 32) bs :: more)).run _ = _ at replay
      rw [Recorder.replayDraws,draw] at replay
      by_cases eq : random = bs
      · exact eq
      · change (if random = bs then Recorder.replayDraws Driver.env next more
          else pure none).run _ = some mid.rng at replay
        rw [ite_eq_right eq] at replay
        cases replay

variable {issue : Issuer} {svc : Responder} {ω : Tape} {r : Recorder}
  {v : Observation} {last : Spec.TlsConn.State} {t : Trace} {b : Wire} {w : Flight}

/-- This uses the logged replay property of the supplied capture alone.
No completeness theorem for that recorder, host budget, or support
condition is needed. -/
public theorem any_first_request (plain : Plain issue)
    {a : (deployment issue svc).Attacker}
    (cap : Captured r (deployment issue svc).address ((deployment issue svc).game.sample a ω)
      v last t b w) :
    Generator.FirstRequest (deployment issue svc) ω (Origins.firstRandom b) 1 := by
  obtain ⟨random,_,_,rng,next,_,_,start,draw,_⟩ := UniformRng.draws issue plain ω
  have setup := initial_rng start
  have len := Origins.firstRandom_length cap
  obtain ⟨_,_,⟨s,init,log⟩,_,_,_,body,_⟩ := cap
  obtain ⟨rest,first⟩ := Origins.ideal_first_draw body
  have same : s = {cfg := (profile issue ω.1.1).cfg, rng} :=
    Spec.Partial.done.inj (init.symm.trans (congrArg Prod.fst start))
  have equal : random.toList = Origins.firstRandom b := by
    apply logged_first (next := next) (grid := ω.2) log _ first
    rw [same]
    exact draw
  unfold Generator.FirstRequest
  refine ⟨len,Nat.zero_lt_one,(by decide : 1 ≤ 64),rng,next,fun _ => 0,setup,?_,Nat.zero_le _⟩
  change (rng.draw Driver.env .publicDrbg 32).run.runFrom (gridHost epoch ω.2 1)
    (fun _ => 0) = _
  rw [draw,equal]
  rfl

namespace Example
open Calibration

variable {derive : Issuance.Derive}
local notation "I" => issuer derive
local notation "R" => Direct.responder front
local notation "D" => deployment I R
local notation "sitePlan" => plan I R

@[expose] public def SeenNonce (derive : Issuance.Derive) (xs : List Bytes) (ω : Tape) : Prop :=
  let d := deployment (issuer derive) R
  ∃ (a : d.Attacker) (r : Recorder), ∃ v last t b w,
    Captured r d.address (d.game.sample a ω) v last t b w ∧ Origins.firstRandom b ∈ xs

public theorem nonce_work : Generator.Match.budget 1 15885 (2^38) ≤ resources.work := by
  decide +kernel

public theorem seen_nonce_bound
    (apart : ∀ s, Spec.Ed25519.publicKey s ≠ Spec.Ed25519.publicKey (derive s))
    (gen : GeneratorSecurity D sitePlan (enrollment I) resources.generator errors.generator)
    (xs : List Bytes) (size : xs.length ≤ 2^38) (lengths : ∀ bs ∈ xs, bs.length = 32) :
    law.probability (SeenNonce derive xs) ≤ (xs.length : Rat) / 256^32 + 1 / 2^64 := by
  have price := Nat.le_trans (Generator.Match.budget_mono
    (Nat.le_refl 1) (Nat.le_refl 15885) size) nonce_work
  have game := Generator.list_bound_of_width (q := resources) (by decide) gen
    (width := 15885) (fun _ hw => aux_width apart hw) price lengths
  refine Rat.le_trans ?_ game
  have sub := law.probability_le_add (P := SeenNonce derive xs)
    (Q := Generator.InList D 1 xs) (Bad := fun _ => False) (by
      rintro ω _ _ ⟨a,r,v,last,t,b,w,cap,mem⟩
      exact ⟨_,mem,any_first_request (Direct.plain (ca apart)) cap⟩)
  rwa [law.probability_false,Rat.add_zero] at sub

end Example
end TlsAuthentication.Witness.Site
