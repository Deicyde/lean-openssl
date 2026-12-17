module

public import TlsAuthentication.Targets.Adversary

/-!
# Packet capacity and actual traffic in an adaptive program

Every wire address, including a literal zero or one, occupies at least
three bits. Every packet octet reserves eight addresses. No branch can
spend more than this capacity, even when the client or server reply is
arbitrary. Drain and disclosure replies are not attacker-supplied packets.
-/

namespace TlsAuthentication.Foundations
open Targets Composition Experiment Spec.TlsConn

/-- Total octet capacity reserved by the network program. -/
@[expose] public def packetCapacity (p : Circuit.Program) : Nat :=
  (p.map fun q => q.packet.length).sum

private theorem address_cost (xs : List Nat) :
    3 * xs.length ≤ Circuit.indicesSize xs := by
  have body : 3 * xs.length ≤ (xs.map fun i => (Circuit.natBits i).length).sum := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      have lower : 3 ≤ (Circuit.natBits x).length := by
        simp only [Circuit.natBits, List.length_append, List.length_replicate,
          List.length_cons, List.length_nil, List.length_map, List.length_range]
        omega
      rw [List.length_cons, List.map_cons, List.sum_cons]
      omega
  exact Nat.le_trans body (Nat.le_add_left _ _)

private theorem packet_cost (q : Circuit.Round) : 24 * q.packet.length ≤ q.size := by
  have count (xs : List (Vector Nat 8)) :
      (xs.flatMap Vector.toList).length = 8 * xs.length := by
    induction xs with
    | nil => rfl
    | cons b xs ih =>
      rw [List.flatMap_cons, List.length_append, Vector.length_toList, ih, List.length_cons]
      omega
  have h := address_cost (q.packet.flatMap Vector.toList)
  rw [count] at h
  unfold Circuit.Round.size
  omega

/-- The description budget alone bounds total packet capacity, even in a
program which spends its entire budget on hard-coded data. -/
public theorem packet_capacity {l : Limits} {p : Circuit.Program} (h : Circuit.Eligible l p) :
    packetCapacity p ≤ l.work / 24 := by
  have cost : 24 * packetCapacity p ≤ Circuit.size p := by
    clear h
    induction p with
    | nil => exact Nat.le_refl 0
    | cons q p ih =>
      have hq := packet_cost q
      change 24 * (q.packet.length + packetCapacity p) ≤ q.size + Circuit.size p
      omega
  have work := h.2
  omega

/-- Bytes contributed to the input BIO by a client API call. -/
@[expose] public def feedBytes : Call → Bytes
  | .bioWrite bs => bs
  | _ => []

/-- Along every branch, the sum of client feeds and server inputs is bounded.
Both continuations range over arbitrary replies, including malformed ones. -/
@[expose] public def TrafficWithin : Nat → Script → Prop
  | _, .stop => True
  | n, .client cmd next =>
      (feedBytes cmd.call).length ≤ n ∧
      ∀ r, TrafficWithin (n - (feedBytes cmd.call).length) (next r)
  | n, .server _ bs next =>
      bs.length ≤ n ∧ ∀ r, TrafficWithin (n - bs.length) (next r)
  | n, .corrupt _ next => ∀ r, TrafficWithin n (next r)

private theorem run_capacity {n : Nat} (pub : PublicInput) (p : Circuit.Program)
    (past : Circuit.Bits) (limit : packetCapacity p ≤ n) :
    TrafficWithin n (Circuit.run pub p past) := by
  induction p generalizing past n with
  | nil => simp [Circuit.run, TrafficWithin]
  | cons q qs ih =>
    change q.packet.length + packetCapacity qs ≤ n at limit
    have tail : packetCapacity qs ≤ n := by omega
    have packet (k : Nat) (bits : Circuit.Bits) :
        ((q.packet.take k).map (fun b => UInt8.ofNat (Circuit.readNat bits b.toList))).length
          ≤ q.packet.length := by simp only [List.length_map, List.length_take]; omega
    rw [Circuit.run]
    dsimp only
    split
    · rw [TrafficWithin]
      exact ⟨Nat.zero_le _, fun _ => ih _ tail⟩
    · rw [TrafficWithin]
      simp only [Command.call, feedBytes]
      exact ⟨Nat.le_trans (packet _ _) (by omega), fun _ =>
        ih _ (Nat.le_sub_of_add_le (Nat.add_comm _ _ ▸ Nat.le_trans
          (Nat.add_le_add_right (packet _ _) _) limit))⟩
    · rw [TrafficWithin]
      exact ⟨Nat.zero_le _, fun _ => ih _ tail⟩
    · rw [TrafficWithin]
      exact ⟨Nat.zero_le _, fun _ => ih _ tail⟩
    · rw [TrafficWithin]
      exact ⟨Nat.le_trans (packet _ _) (by omega), fun _ =>
        ih _ (Nat.le_sub_of_add_le (Nat.add_comm _ _ ▸ Nat.le_trans
          (Nat.add_le_add_right (packet _ _) _) limit))⟩
    · split
      · rw [TrafficWithin]
        exact fun _ => ih _ tail
      · exact True.intro
    · exact True.intro

/-- The packet budget applies to every adaptive branch, for any initial input. -/
public theorem branch_capacity {l : Limits} {p : Circuit.Program}
    (h : Circuit.Eligible l p) (pub : PublicInput) (past : Circuit.Bits) :
    TrafficWithin (l.work / 24) (Circuit.run pub p past) :=
  run_capacity pub p past (packet_capacity h)

private theorem compiled_capacity {S : Type} (srv : Server S) (script : Script)
    (s : S) (pending : History) (sent : List ServerSend)
    {log : List (Call × Result)} {world : World} {n : Nat} (h : TrafficWithin n script)
    (b : Branch ((compile srv script s pending).plan sent) log world) :
    (log.flatMap fun pair => feedBytes pair.1).length ≤ n := by
  induction script generalizing s pending sent log world n with
  | stop =>
    rw [compile, Schedule.plan] at b
    cases b
    exact Nat.zero_le _
  | client cmd next ih =>
    rw [compile, Schedule.plan] at b
    rw [TrafficWithin] at h
    cases b with
    | @ask _ _ r rest _ tail =>
      rw [List.flatMap_cons, List.length_append]
      dsimp only at tail
      split at tail
      · cases tail
        simpa using h.1
      · exact Nat.le_trans (Nat.add_le_add_left (ih r s [] _ (h.2 r) tail) _)
          (Nat.le_of_eq (Nat.add_sub_of_le h.1))
  | server id bs next ih =>
    rw [TrafficWithin] at h
    rw [compile] at b
    exact Nat.le_trans (ih _ _ _ _ (h.2 _) b) (Nat.sub_le _ _)
  | corrupt key next ih =>
    rw [TrafficWithin] at h
    rw [compile] at b
    exact ih _ _ _ _ (h _) b

/-- The exact feed stream used by Wire.FromBIO is bounded on every compiled
branch, without relying on acceptance, server honesty, or the distribution. -/
public theorem feed_capacity {S : Type} {l : Limits} {p : Circuit.Program}
    (h : Circuit.Eligible l p) (pub : PublicInput) (srv : Server S) (s : S)
    {log : List (Call × Result)} {world : World}
    (b : Branch ((compile srv (Circuit.run pub p (Circuit.initialBits pub)) s []).plan [])
      log world) :
    (log.flatMap fun pair => feedBytes pair.1).length ≤ l.work / 24 :=
  compiled_capacity srv _ s [] [] (branch_capacity h pub _) b

end TlsAuthentication.Foundations
