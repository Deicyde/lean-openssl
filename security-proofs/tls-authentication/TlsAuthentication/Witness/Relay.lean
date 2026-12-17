module

public import TlsAuthentication.Calibration

/-!
# A fixed-width network relay

Five actual circuit rounds. The client and server payloads are copied from the
public replies, with no access to private state. The two forwarding rounds halt
on an empty reply. Their correctness on the normal path still requires a proof
of the chosen encoding widths for a particular deployment.
-/

namespace TlsAuthentication.Witness.Relay
open Targets Targets.Circuit Spec.TlsConn

/-- Absolute wire addresses. The first two wires are reserved for constants. -/
@[expose] public def copy (start : Nat) : Nat → List (Vector Nat 8)
  | 0 => []
  | n+1 => #v[start, start+1, start+2, start+3, start+4, start+5, start+6, start+7] ::
      copy (start+8) n

private theorem copy_length (a n : Nat) : (copy a n).length = n := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih => simp [copy, ih]

@[expose] public def payload (xs : Bytes) : Bits :=
  xs.flatMap fun b => (List.range 8).map b.toNat.testBit

private theorem payload_length (xs : Bytes) : (payload xs).length = 8 * xs.length := by
  induction xs with
  | nil => rfl
  | cons b bs ih =>
    simp only [payload, List.flatMap_cons, List.length_append, List.length_map,
      List.length_range, List.length_cons] at *
    omega

private theorem bit_at (pre tail : Bits) (b : UInt8) (i : Nat) (hi : i < 8) :
    wire (pre ++ ((List.range 8).map b.toNat.testBit ++ tail)) (pre.length + i) =
      b.toNat.testBit i := by
  unfold wire
  rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
    List.getElem?_append_left (by simpa), List.getElem?_map, List.getElem?_range hi]
  rfl

private theorem unpack : ∀ b : UInt8,
    UInt8.ofNat (((List.range 8).map b.toNat.testBit).foldr
      (fun bit n => 2 * n + if bit then 1 else 0) 0) = b := by
  have h : ∀ j : Fin 256,
      UInt8.ofNat (((List.range 8).map j.val.testBit).foldr
        (fun bit n => 2 * n + if bit then 1 else 0) 0) = UInt8.ofNat j.val := by
    set_option maxHeartbeats 3000000 in decide +kernel
  intro b
  exact (h ⟨b.toNat, b.toNat_lt⟩).trans UInt8.ofNat_toNat

private theorem first (pre tail : Bits) (b : UInt8) :
    UInt8.ofNat (readNat (pre ++ ((List.range 8).map b.toNat.testBit ++ tail))
      [pre.length, pre.length+1, pre.length+2, pre.length+3, pre.length+4,
        pre.length+5, pre.length+6, pre.length+7]) = b := by
  have h := bit_at pre tail b 0 (by decide)
  rw [Nat.add_zero] at h
  simp only [readNat, List.foldr_cons, List.foldr_nil, h, bit_at pre tail b 1 (by decide),
    bit_at pre tail b 2 (by decide), bit_at pre tail b 3 (by decide),
    bit_at pre tail b 4 (by decide), bit_at pre tail b 5 (by decide),
    bit_at pre tail b 6 (by decide), bit_at pre tail b 7 (by decide)]
  exact unpack b

/-- Copying uses the actual bit order and out-of-range semantics of Circuit.run. -/
public theorem copy_payload (pre : Bits) (xs : Bytes) :
    ((copy pre.length xs.length).map fun byte =>
      UInt8.ofNat (readNat (pre ++ payload xs) byte.toList)) = xs := by
  induction xs generalizing pre with
  | nil => rfl
  | cons b bs ih =>
    let bits := (List.range 8).map b.toNat.testBit
    have h := ih (pre ++ bits)
    rw [List.length_append, show bits.length = 8 by simp [bits], List.append_assoc] at h
    change UInt8.ofNat (readNat (pre ++ (bits ++ payload bs))
      [pre.length, pre.length+1, pre.length+2, pre.length+3, pre.length+4,
        pre.length+5, pre.length+6, pre.length+7]) ::
      ((copy (pre.length+8) bs.length).map fun byte =>
        UInt8.ofNat (readNat (pre ++ (bits ++ payload bs)) byte.toList)) = b :: bs
    rw [h, show bits = (List.range 8).map b.toNat.testBit from rfl, first]


/-- Public header size, ClientHello record size, and server reply size in bytes
except for publicBits, which counts bits in Circuit.initialBits. -/
public structure Widths where
  publicBits : Nat
  hello : Nat
  reply : Nat

/-- Prefix before the octets encoding, including both constant wires, the first
connect return (-1), the retBytes tag and the positive BIO_read count. -/
@[expose] public def Widths.clientBase (w : Widths) : Nat :=
  2 + w.publicBits + (clientReply (.ret (-1))).length + 2 + (intBits w.hello).length

@[expose] public def Widths.serverBase (w : Widths) : Nat :=
  w.clientBase + (natBits w.hello).length + 8 * w.hello

@[expose] public def connect : Round :=
  ⟨[], #v[1,0,0], [], [], []⟩

@[expose] public def drain : Round :=
  ⟨[], #v[1,1,0], List.replicate 16 1, [], []⟩

/-- The second unary length bit is set for lengths of at least two. A missing
wire reads false. A cleared tag halts before contacting the server. -/
@[expose] public def send (w : Widths) : Round :=
  ⟨[], #v[w.clientBase+1,0,w.clientBase+1], [], List.replicate 16 1,
    copy (w.clientBase + (natBits w.hello).length) w.hello⟩

@[expose] public def feed (w : Widths) : Round :=
  ⟨[], #v[0,w.serverBase+1,0], [], List.replicate 16 1,
    copy (w.serverBase + (natBits w.reply).length) w.reply⟩

@[expose] public def program (w : Widths) : Program :=
  [connect, drain, send w, feed w, connect]

private theorem log_pos {n : Nat} (h : 2 ≤ n) : 0 < n.log2 := by
  have hh := (Nat.log2_lt (n := n) (k := 1) (by omega)).mp
  have : ¬n.log2 < 1 := fun hlt => (by have := hh hlt; omega)
  omega

private theorem nonempty_flag (pre : Bits) (xs : Bytes) (h : 2 ≤ xs.length) :
    wire (pre ++ octets xs) (pre.length + 1) = true := by
  have hp := log_pos h
  unfold wire octets vectorBits natBits
  rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left,
    List.getElem?_append_left (by simp; omega), List.getElem?_append_left (by simp),
    List.getElem?_append_left (by simp; omega), List.getElem?_replicate, ite_eq_left (by omega)]
  rfl

private theorem empty_flag (pre : Bits) :
    wire (pre ++ octets []) (pre.length + 1) = false := by
  unfold wire
  rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left]
  rfl

private theorem copy_octets (pre : Bits) (xs : Bytes) (bound : xs.length ≤ 65535) :
    (((copy (pre.length + (natBits xs.length).length) xs.length).take 65535).map
      fun byte => UInt8.ofNat (readNat (pre ++ octets xs) byte.toList)) = xs := by
  rw [List.take_of_length_le (by rw [copy_length]; exact bound)]
  have hc := copy_payload (pre ++ natBits xs.length) xs
  rw [List.length_append, List.append_assoc] at hc
  exact hc

private theorem full_count (past : Bits) :
    readNat (gates past []) (List.replicate 16 1) = 65535 := by
  have aux (k : Nat) : readNat (gates past []) (List.replicate k 1) + 1 = 2^k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [List.replicate_succ, Nat.pow_succ]
      change 2 * readNat (gates past []) (List.replicate k 1) + 1 + 1 = 2 ^ k * 2
      omega
  have := aux 16
  omega

/-- The same two initial calls for every public input and every first response. -/
public theorem start (w : Widths) (p : PublicInput) :
    run p (program w) (initialBits p) =
      .client .connect fun r => .client (.drain 65535) fun t =>
        run p [send w, feed w, connect] (initialBits p ++ clientReply r ++ clientReply t) := by
  change Script.client .connect (fun r =>
    run p [drain, send w, feed w, connect] (initialBits p ++ clientReply r)) = _
  refine congrArg (Script.client .connect) (funext ?_)
  intro r
  rw [← full_count (initialBits p ++ clientReply r)]
  rfl

/-- After the server reply, the last connect does not depend on the feed return. -/
public theorem finish (p : PublicInput) (past : Bits) :
    run p [connect] past = .client .connect (fun _ => .stop) := by rfl

public theorem feed_empty (w : Widths) (p : PublicInput) (past : Bits)
    (width : (gates past []).length = w.serverBase) :
    run p [feed w, connect] (past ++ octets []) = .stop := by
  have hf := empty_flag (gates past [])
  rw [width] at hf
  have ht : readNat (gates (past ++ octets []) (feed w).code) (feed w).tag.toList = 0 := by
    change readNat (gates past [] ++ octets []) [0,w.serverBase+1,0] = 0
    simp only [readNat, List.foldr_cons, List.foldr_nil, hf]
    rfl
  rw [run]
  simp only [ht]

public theorem feed_bytes (w : Widths) (p : PublicInput) (past : Bits) (xs : Bytes)
    (width : (gates past []).length = w.serverBase)
    (len : xs.length = w.reply) (lo : 2 ≤ w.reply) (hi : w.reply ≤ 65535) :
    run p [feed w, connect] (past ++ octets xs) =
      .client (.feed xs) fun _ => .client .connect fun _ => .stop := by
  have hf := nonempty_flag (gates past []) xs (by omega)
  rw [width] at hf
  have ht : readNat (gates (past ++ octets xs) (feed w).code) (feed w).tag.toList = 2 := by
    change readNat (gates past [] ++ octets xs) [0,w.serverBase+1,0] = 2
    simp only [readNat, List.foldr_cons, List.foldr_nil, hf]
    rfl
  have hc := copy_octets (gates past []) xs (by omega)
  rw [width, len] at hc
  have packet : (((feed w).packet.take
      (readNat (gates (past ++ octets xs) (feed w).code) (feed w).count)).map
      fun byte => UInt8.ofNat (readNat (gates (past ++ octets xs) (feed w).code) byte.toList)) = xs := by
    change (((feed w).packet.take (readNat (gates (past ++ octets xs) []) (List.replicate 16 1))).map
      fun byte => UInt8.ofNat (readNat (gates (past ++ octets xs) []) byte.toList)) = xs
    rw [full_count]
    exact hc
  rw [run]
  simp only [ht, packet]
  rfl


/-- Public replies up to and including the drain. -/
@[expose] public def drainedBits (p : PublicInput) (r : Result) : Bits :=
  initialBits p ++ clientReply (.ret (-1)) ++ clientReply r

private theorem gates_length (past : Bits) : (gates past []).length = 2 + past.length := by
  change past.length + 1 + 1 = _
  omega

private theorem int_width (n : Nat) : (intBits n).length = 2 * n.log2 + 4 := by
  change (natBits n).length + 1 = _
  simp only [natBits, List.length_cons, List.length_append,
    List.length_replicate, List.length_nil, List.length_map, List.length_range]
  omega

public theorem send_empty (w : Widths) (p : PublicInput)
    (pub : (initialBits p).length = w.publicBits) (lo : 2 ≤ w.hello) :
    run p [send w, feed w, connect] (drainedBits p (.retBytes (-1) [])) = .stop := by
  let past := drainedBits p (.retBytes (-1) [])
  have short : (gates past []).length ≤ w.clientBase + 1 := by
    have := log_pos lo
    rw [gates_length]
    simp only [past, drainedBits, List.length_append, Widths.clientBase, pub, int_width,
      show (clientReply (.retBytes (-1) [])).length = 9 by rfl]
    omega
  have hf : wire (gates past []) (w.clientBase+1) = false := by
    unfold wire
    rw [List.getElem?_eq_none short]
    rfl
  have ht : readNat (gates past (send w).code) (send w).tag.toList = 0 := by
    change readNat (gates past []) [w.clientBase+1,0,w.clientBase+1] = 0
    simp only [readNat, List.foldr_cons, List.foldr_nil, hf]
    rfl
  change run p [send w, feed w, connect] past = _
  rw [run]
  simp only [ht]

/-- A normal BIO_read returns the byte count and bytes. This theorem exposes
the precise server continuation for both the empty and full reply cases. -/
public theorem send_bytes (w : Widths) (p : PublicInput) (xs : Bytes)
    (pub : (initialBits p).length = w.publicBits)
    (len : xs.length = w.hello) (lo : 2 ≤ w.hello) (hi : w.hello ≤ 65535) :
    let past := drainedBits p (.retBytes xs.length xs)
    run p [send w, feed w, connect] past =
      (.server 0 xs fun bs => run p [feed w, connect] (past ++ octets bs)) ∧
    (gates past []).length = w.serverBase := by
  let pre := initialBits p ++ clientReply (.ret (-1)) ++ ([false, true] ++ intBits xs.length)
  have width : (gates pre []).length = w.clientBase := by
    rw [gates_length]
    simp only [pre, List.length_append, List.length_cons, List.length_nil,
      Widths.clientBase, len, pub]
    omega
  have shape : drainedBits p (.retBytes xs.length xs) = pre ++ octets xs := by
    simp only [pre, drainedBits, clientReply, List.append_assoc]
  dsimp only
  rw [shape]
  constructor
  · have hf := nonempty_flag (gates pre []) xs (by omega)
    rw [width] at hf
    have ht : readNat (gates (pre ++ octets xs) (send w).code) (send w).tag.toList = 5 := by
      change readNat (gates pre [] ++ octets xs) [w.clientBase+1,0,w.clientBase+1] = 5
      simp only [readNat, List.foldr_cons, List.foldr_nil, hf]
      rfl
    have hc := copy_octets (gates pre []) xs (by omega)
    rw [width, len] at hc
    have packet : (((send w).packet.take
        (readNat (gates (pre ++ octets xs) (send w).code) (send w).count)).map
        fun byte => UInt8.ofNat (readNat (gates (pre ++ octets xs) (send w).code) byte.toList)) = xs := by
      change (((send w).packet.take (readNat (gates (pre ++ octets xs) []) (List.replicate 16 1))).map
        fun byte => UInt8.ofNat (readNat (gates (pre ++ octets xs) []) byte.toList)) = xs
      rw [full_count]
      exact hc
    rw [run]
    simp only [ht, packet]
    rfl
  · change (gates pre [] ++ (natBits xs.length ++ payload xs)).length = _
    rw [List.length_append, width, List.length_append, payload_length, len, Widths.serverBase]
    omega


private theorem nat_width (n : Nat) (h : n < 2^32) : (natBits n).length ≤ 65 := by
  by_cases hz : n = 0
  · subst n; decide +kernel
  have := (Nat.log2_lt hz).mpr h
  simp only [natBits, List.length_append, List.length_replicate, List.length_cons,
    List.length_nil, List.length_map, List.length_range]
  omega

private theorem index_bound (indices : List Nat) (len : indices.length < 2^32)
    (addr : ∀ i ∈ indices, i < 2^32) :
    indicesSize indices ≤ 65 + 65 * indices.length := by
  have bound (xs : List Nat) (h : ∀ i ∈ xs, i < 2^32) :
      (xs.map fun i => (natBits i).length).sum ≤ 65 * xs.length := by
    induction xs with
    | nil => simp
    | cons i is ih =>
      have hi := nat_width i (h i (by simp))
      have hr := ih (fun j hj => h j (by simp [hj]))
      rw [List.map_cons, List.sum_cons, List.length_cons]
      omega
  exact Nat.add_le_add (nat_width _ len) (bound _ addr)

private theorem copy_bound (a n : Nat) :
    ((copy a n).flatMap Vector.toList).length = 8*n ∧
      ∀ i ∈ (copy a n).flatMap Vector.toList, i < a + 8*n := by
  induction n generalizing a with
  | zero => simp [copy]
  | succ n ih =>
    obtain ⟨len,addr⟩ := ih (a+8)
    rw [copy, List.flatMap_cons]
    constructor
    · rw [List.length_append, Vector.length_toList, len]
      omega
    · intro i hi
      rcases List.mem_append.mp hi with h | h
      · change i ∈ [a,a+1,a+2,a+3,a+4,a+5,a+6,a+7] at h
        simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        omega
      · have := addr i h
        omega

private theorem forward_size (tag : Vector Nat 3) (a n : Nat)
    (h : a + 8*n ≤ 2^32) (hn : n ≤ 8192)
    (htag : ∀ i ∈ tag.toList, i < 2^32) :
    Round.size ⟨[], tag, [], List.replicate 16 1, copy a n⟩ ≤ 4300000 := by
  obtain ⟨len,addr⟩ := copy_bound a n
  have hp := index_bound _ (by rw [len]; omega : ((copy a n).flatMap Vector.toList).length < 2^32)
    (fun i hi => Nat.lt_of_lt_of_le (addr i hi) h)
  rw [len] at hp
  have ht := index_bound tag.toList (by rw [Vector.length_toList]; decide) htag
  rw [Vector.length_toList] at ht
  have hc : indicesSize (List.replicate 16 1) ≤ 100 := by decide +kernel
  have he : indicesSize [] = 3 := by rfl
  change indicesSize [] + indicesSize tag.toList + indicesSize [] +
    indicesSize (List.replicate 16 1) + indicesSize ((copy a n).flatMap Vector.toList) ≤ _
  omega

/-- The actual description fits the calibrated budget, including the wire
addresses for every byte. These upper bounds do not require a successful run. -/
public theorem eligible (w : Widths) (pub : w.publicBits ≤ 2^24)
    (hc : w.hello ≤ 8192) (hr : w.reply ≤ 8192) :
    Eligible Calibration.network (program w) := by
  have ch := nat_width w.hello (by omega)
  have sh := nat_width w.reply (by omega)
  have iw : (intBits w.hello).length ≤ 66 := by
    change (natBits w.hello).length + 1 ≤ 66
    omega
  have c : w.clientBase ≤ 2^24 + 76 := by
    rw [Widths.clientBase, show (clientReply (.ret (-1))).length = 6 by rfl]
    omega
  have s : w.serverBase ≤ 2^24 + 65677 := by
    rw [Widths.serverBase]
    omega
  have sent : (send w).size ≤ 4300000 := by
    apply forward_size _ _ _ (by omega) hc
    change ∀ i ∈ [w.clientBase+1,0,w.clientBase+1], i < 2^32
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    intro i hi
    omega
  have fed : (feed w).size ≤ 4300000 := by
    apply forward_size _ _ _ (by omega) hr
    change ∀ i ∈ [0,w.serverBase+1,0], i < 2^32
    simp only [List.mem_cons, List.not_mem_nil, or_false]
    intro i hi
    omega
  have costs : connect.size ≤ 100 ∧ drain.size ≤ 200 := by decide +kernel
  constructor
  · change 5 ≤ 64; decide
  · change connect.size + (drain.size + ((send w).size + ((feed w).size +
      (connect.size + 0)))) ≤ 2^24
    omega


open Experiment

/-- The four visible client calls on the normal branch. The two final replies
are unrestricted. Receiving the bytes and authenticating the peer are separate
questions. -/
@[expose] public def normalLog (xs ys : Bytes) (writeResult finalResult : Result) :
    List (Call × Result) :=
  [(.connect, .ret (-1)), (.bioRead 65535, .retBytes xs.length xs),
    (.bioWrite ys, writeResult), (.connect, finalResult)]

@[expose] public def normalHistory (xs ys : Bytes) (op : Signing) (peer : ServerSend)
    (writeResult finalResult : Result) : History :=
  [.client .connect (.ret (-1)), .client (.bioRead 65535) (.retBytes xs.length xs),
   .input 0 xs, .sign op, .finish 0 peer, .output 0 ys,
   .client (.bioWrite ys) writeResult, .client .connect finalResult]

private theorem prefixes_cons (P : History → Prop) (x : Entry) (h : History) :
    (∀ pre, pre <+: x :: h → P pre) ↔ P [] ∧ (∀ t, t <+: h → P (x :: t)) := by
  constructor
  · intro all
    exact ⟨all [] List.nil_prefix, fun t ht => all _ ((List.prefix_cons_inj x).mpr ht)⟩
  · rintro ⟨hn, hc⟩ pre hp
    rcases List.prefix_cons_iff.mp hp with rfl | ⟨t,rfl,ht⟩
    · exact hn
    · exact hc t ht

private theorem causal (xs ys : Bytes) (op : Signing) (peer : ServerSend)
    (wr last : Result) :
    ∀ pre, pre <+: normalHistory xs ys op peer wr last →
      inputFor 0 pre <+: drained pre ∧ fed pre <+: outputFor 0 pre := by
  unfold normalHistory
  simp only [prefixes_cons, List.prefix_nil, forall_eq]
  simp [inputFor, drained, clientLog, fed, outputFor]

private theorem delivered_normal (v : Observation) (xs ys : Bytes)
    (op : Signing) (peer : ServerSend) (wr last : Result)
    (sid : op.sid = 0) (log : v.log = normalLog xs ys wr last) :
    Delivered (normalHistory xs ys op peer wr last) v := by
  refine ⟨0, ⟨?_, ?_, causal xs ys op peer wr last⟩, ?_, ?_⟩
  · rw [log]
    rfl
  · simp [normalHistory, sid]
  · simp [inputFor, drained, clientLog, normalHistory]
  · simp [outputFor, fed, clientLog, normalHistory]


/-- Reconstruct the actual private history of the eligible program on the
normal branch. The receive equation is the local shape of a one-flight send.
No claim here that the client's connect succeeds or that this branch is likely. -/
public theorem history_normal {S : Type} (srv : Server S) (s next : S) (w : Widths)
    (p : PublicInput) (xs ys : Bytes) (op : Signing) (peer : ServerSend)
    (wr last : Result) (pub : (initialBits p).length = w.publicBits)
    (cx : xs.length = w.hello) (cy : ys.length = w.reply)
    (hx : 2 ≤ w.hello ∧ w.hello ≤ 8192) (hy : 2 ≤ w.reply ∧ w.reply ≤ 8192)
    (receive : srv.receive s 0 xs = (next, ys, [.sign op, .finish 0 peer])) :
    history srv (run p (program w) (initialBits p)) s (normalLog xs ys wr last) =
      normalHistory xs ys op peer wr last := by
  obtain ⟨sendEq, hw⟩ := send_bytes w p xs pub cx hx.1 (by omega)
  have feedEq := feed_bytes w p _ ys hw cy hy.1 (by omega)
  rw [start, normalLog]
  unfold drainedBits at sendEq feedEq
  have no : Result.ret (-1) ≠ Result.ret 1 := by decide
  simp only [List.append_assoc] at sendEq feedEq
  simp [history, Command.call, no, sendEq, receive, feedEq, normalHistory]

/-- Exact delivery and causality on every prefix of the reconstructed history.
This is conditional on the observed log and the server's receive equation. -/
public theorem delivered {S : Type} (srv : Server S) (s next : S) (w : Widths)
    (p : PublicInput) (xs ys : Bytes) (op : Signing) (peer : ServerSend)
    (wr last : Result) (v : Observation)
    (pub : (initialBits p).length = w.publicBits)
    (cx : xs.length = w.hello) (cy : ys.length = w.reply)
    (hx : 2 ≤ w.hello ∧ w.hello ≤ 8192) (hy : 2 ≤ w.reply ∧ w.reply ≤ 8192)
    (receive : srv.receive s 0 xs = (next, ys, [.sign op, .finish 0 peer]))
    (sid : op.sid = 0) (log : v.log = normalLog xs ys wr last) :
    Delivered (history srv (run p (program w) (initialBits p)) s v.log) v := by
  rw [log, history_normal srv s next w p xs ys op peer wr last pub cx cy hx hy receive]
  exact delivered_normal v xs ys op peer wr last sid log


/-- The ordinary empty-BIO error reply leaves the server untouched. -/
public theorem delivered_empty {S : Type} (srv : Server S) (s : S) (w : Widths)
    (p : PublicInput) (v : Observation) (pub : (initialBits p).length = w.publicBits)
    (lo : 2 ≤ w.hello)
    (log : v.log = [(.connect, .ret (-1)), (.bioRead 65535, .retBytes (-1) [])]) :
    Delivered (history srv (run p (program w) (initialBits p)) s v.log) v := by
  have stop := send_empty w p pub lo
  unfold drainedBits at stop
  simp only [List.append_assoc] at stop
  have no : Result.ret (-1) ≠ Result.ret 1 := by decide
  rw [start, log]
  simp only [history, Command.call, ne_eq, not_true_eq_false, ite_false, Prod.mk.injEq,
    and_self, true_and, reduceCtorEq, no, List.append_assoc, stop]
  refine ⟨0, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [log]; rfl
  · simp
  · simp only [prefixes_cons, List.prefix_nil, forall_eq]
    simp [inputFor, drained, clientLog, fed, outputFor]
  · rfl
  · rfl

/-- If the server consumes the input silently (including no signing or finish
record), the relay never writes a fabricated packet into the client BIO. -/
public theorem delivered_silent {S : Type} (srv : Server S) (s next : S) (w : Widths)
    (p : PublicInput) (xs : Bytes) (v : Observation)
    (pub : (initialBits p).length = w.publicBits)
    (cx : xs.length = w.hello) (hx : 2 ≤ w.hello ∧ w.hello ≤ 8192)
    (receive : srv.receive s 0 xs = (next, [], []))
    (log : v.log = [(.connect, .ret (-1)), (.bioRead 65535, .retBytes xs.length xs)]) :
    Delivered (history srv (run p (program w) (initialBits p)) s v.log) v := by
  obtain ⟨sendEq, hw⟩ := send_bytes w p xs pub cx hx.1 (by omega)
  have stop := feed_empty w p _ hw
  unfold drainedBits at sendEq stop
  simp only [List.append_assoc] at sendEq stop
  have no : Result.ret (-1) ≠ Result.ret 1 := by decide
  rw [start, log]
  simp only [history, Command.call, ne_eq, not_true_eq_false, ite_false, Prod.mk.injEq,
    and_self, true_and, reduceCtorEq, no, List.append_assoc, sendEq, stop, receive,
    List.cons_append, List.nil_append]
  refine ⟨0, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · rw [log]; rfl
  · simp
  · simp only [prefixes_cons, List.prefix_nil, forall_eq]
    simp [inputFor, drained, clientLog, fed, outputFor]
  · simp [inputFor, drained, clientLog]
  · rfl

end TlsAuthentication.Witness.Relay
