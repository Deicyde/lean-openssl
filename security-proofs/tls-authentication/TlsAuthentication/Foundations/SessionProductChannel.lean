module

public import TlsAuthentication.Foundations.SessionProduct
import all TlsAuthentication.Foundations.Channel
import all tls.KeySchedule

/-!
# Concrete schedule, record and Finished sampling

The reserve is shared by games compared on the same point. Each player
may depend on all other draws and on both sides of its own interval. The
privacy and integrity players use the same key and IV. Their independence
from that key is separate from the Finished player's independence from its
challenge. No independence between these three players is required.
-/

namespace TlsAuthentication.Foundations.Origins.SessionProduct
open Targets Composition Spec.Tls13 Spec.TlsConn Spec.Tlsext

variable {Ω : Type} (base : Law Ω) (q : Resources) (n : Nat) (s : Suite)

@[expose] public def keyWidth : Nat := s.keyLen + s.ivLen
@[expose] public def blockWidth : Nat := keyWidth s + s.hash.L
@[expose] public def scheduleWidth : Nat := s.hash.L + 16 * blockWidth s

/-- The maximum over the three offered suites suffices for all sixteen
distinct expansion queries, even if every response includes a Finished key. -/
public theorem schedule_width (offer : Channel.Offered s) : scheduleWidth s ≤ 1520 := by
  rcases offer with rfl | rfl | rfl <;> decide +kernel

public abbrev Compiler (Ω : Type) (l : Limits) := Outside Ω → EligiblePlayer l

/-- The real schedule uses the reserve's first digest. The ideal table
consumes the subsequent bytes, as in the original expandGuess. -/
@[expose] public def scheduleChallenge (space : scheduleWidth s ≤ n)
    (p : Compiler Ω (q.limits 16)) :
    Oracle.Challenge (law base q n) (q.limits 16)
      (s.hash.L + 16 * (s.keyLen + s.ivLen + s.hash.L)) :=
  reserveChallenge base q n 0 (scheduleWidth s) (by simpa using space) p

@[expose] public def branch (offer : Channel.Offered s)
    (group : NamedGroup) (supported : group ∈ supportedGroups)
    (exchange : Oracle.Challenge (law base q n) (q.limits 0)
      (Channel.clientWidth group + Channel.serverWidth group + s.hash.L))
    (space : scheduleWidth s ≤ n) (expand : Compiler Ω (q.limits 16)) :
    Branch (law base q n) q where
  suite := s
  offered := offer
  group := group
  supported := supported
  exchange := exchange
  expand := scheduleChallenge base q n s space expand

/-- A fixed interval is chosen before the draw. Application responses
consume only the key and IV, while handshake responses also consume the
next digest-length interval. -/
@[expose] public def terminal (offer : Channel.Offered s) (offset : Nat)
    (fit : offset + blockWidth s ≤ n) (privacy integrity : Compiler Ω q.records)
    (finish : Compiler Ω (q.limits 1)) : Terminal (law base q n) q where
  suite := s
  offered := offer
  privacy := reserveChallenge base q n offset (keyWidth s)
    (Nat.le_trans (Nat.add_le_add_left (Nat.le_add_right _ _) _) fit) privacy
  integrity := reserveChallenge base q n offset (keyWidth s)
    (Nat.le_trans (Nat.add_le_add_left (Nat.le_add_right _ _) _) fit) integrity
  finish := reserveChallenge base q n (offset + keyWidth s) s.hash.L
    (by rw [Nat.add_assoc]; exact fit) finish

/-- Replacing the channel challenge by its first digest aligns the
key used in the next game with that exact reserve interval. -/
public theorem schedule_head (space : scheduleWidth s ≤ n)
    (p : Compiler Ω (q.limits 16)) (x : Draw Ω) :
    ((scheduleChallenge base q n s space p).tape x).take s.hash.L = slice 0 s.hash.L x := by
  change (slice 0 (scheduleWidth s) x).take s.hash.L = _
  unfold slice
  rw [List.take_take, Nat.min_eq_left (show s.hash.L ≤ scheduleWidth s from Nat.le_add_right _ _)]

/-- A handshake's key, IV and Finished bytes form one contiguous
response. All three game tapes here are sampled from the same draw. -/
public theorem terminal_tapes (offer : Channel.Offered s) (offset : Nat)
    (fit : offset + blockWidth s ≤ n) (privacy integrity : Compiler Ω q.records)
    (finish : Compiler Ω (q.limits 1)) (x : Draw Ω) :
    let t := terminal base q n s offer offset fit privacy integrity finish
    t.privacy.tape x = slice offset (keyWidth s) x ∧
    t.integrity.tape x = t.privacy.tape x ∧
    t.privacy.tape x ++ t.finish.tape x = slice offset (blockWidth s) x := by
  refine ⟨rfl, rfl, ?_⟩
  change slice offset (keyWidth s) x ++ slice (offset + keyWidth s) s.hash.L x = _
  unfold slice blockWidth
  rw [List.take_add, List.drop_drop]

end TlsAuthentication.Foundations.Origins.SessionProduct
