module

public import TlsAuthentication.Foundations.SignPacketFrame
public import TlsAuthentication.Foundations.Capture

/-!
# Reading the terminal signature from the captured message

Every supported history has a unique captured stream. We use this
stream to specify the values of the wires, without treating decrypted
records as extra public inputs to the signing game.
-/

namespace TlsAuthentication.Foundations.Signatures.Order.SignPacket
open Targets Targets.Recorder Circuit Composition Experiment Online Spec.TlsConn Spec.Tlsext

variable {Ω S : Type} {d : Deployment Ω S} {plan : ServicePlan S}
  {en : Enrollment Ω} {q : Resources} {a : d.Attacker} {z : Advice d}

public theorem exists_stream (v : Supported d plan q a z) :
    ∃ b x last t w, execute (spec d.address) (d.game.sample a v.val).input = .done x ∧
      Captured (instrument Recorder.actual) d.address (d.game.sample a v.val) x last t b w := by
  obtain ⟨_,_,x,run,_,_,last,t,b,w,cap,_⟩ := v.property.2
  exact ⟨b,x,last,t,w,run,cap⟩

@[expose] public noncomputable def stream (v : Supported d plan q a z) : Wire :=
  (exists_stream v).choose

public theorem stream_eq (v : Supported d plan q a z)
    {x : Observation} {last : Spec.TlsConn.State} {t : Trace} {b : Wire} {w : Flight}
    (run : execute (spec d.address) (d.game.sample a v.val).input = .done x)
    (cap : Captured (instrument Recorder.actual) d.address (d.game.sample a v.val) x last t b w) :
    stream v = b := by
  obtain ⟨y,_,_,_,done,other⟩ := (exists_stream v).choose_spec
  obtain rfl := Spec.Partial.done.inj (run.symm.trans done)
  exact (other.unique cap).2.2.1

/-- Concatenated handshake plaintext, before removing the message headers. -/
@[expose] public noncomputable def raw (v : Supported d plan q a z) : Bytes :=
  (stream v).encryptedFlight

@[expose] public noncomputable def offset (v : Supported d plan q a z) : Nat :=
  (preceding (stream v)).length

public theorem supported_at (env : Conditional.Environment d plan en q)
    (v : Supported d plan q a z) :
    At (raw v) (offset v) (needed a.val.length v) := by
  obtain ⟨fixed,_,x,run,yes,_,last,t,b,w,cap,allow,_⟩ := v.property.2
  have trace : Recorded d plan a z v.val x w := ⟨v.property.1,fixed,run,yes,last,t,b,cap⟩
  rw [raw,offset,stream_eq v run cap,needed,live,Synthesis.tape_eq _ v.property.2 run]
  exact captured cap (policy_final env trace allow)

@[expose] public noncomputable def octet (v : Supported d plan q a z) (j : Nat) : UInt8 :=
  (raw v)[offset v + j]?.getD 0

@[expose] public noncomputable def flag (v : Supported d plan q a z) (j b : Nat) : Bool :=
  (octet v j).toNat.testBit b

private theorem read (env : Conditional.Environment d plan en q)
    (v : Supported d plan q a z) :
    ∃ alg tail, scheme (needed a.val.length v).tag = some alg ∧
      ∀ j, octet v j = (header alg (needed a.val.length v).right.length ++
        ((needed a.val.length v).right ++ tail))[j]?.getD 0 := by
  obtain ⟨alg,pre,post,eq,len,bytes⟩ := supported_at env v
  refine ⟨alg,post,eq,?_⟩
  intro j
  rw [octet,bytes,←len,List.getElem?_append_right (by omega),Nat.add_sub_cancel_left,
    List.append_assoc]

public theorem fields (env : Conditional.Environment d plan en q)
    (v : Supported d plan q a z) :
    ∃ alg, scheme (needed a.val.length v).tag = some alg ∧
      octet v 4 = hi alg.toNat ∧ octet v 5 = lo alg.toNat ∧
      octet v 6 = hi (needed a.val.length v).right.length ∧
      octet v 7 = lo (needed a.val.length v).right.length := by
  obtain ⟨alg,_,eq,atByte⟩ := read env v
  exact ⟨alg,eq,atByte 4,atByte 5,atByte 6,atByte 7⟩

/-- Variable positions in the original reassembled stream, including the
two length octets even for a hypothetical zero-length signature. -/
public theorem right_byte (env : Conditional.Environment d plan en q)
    (v : Supported d plan q a z) (j : Nat) (h : j < (needed a.val.length v).right.length) :
    octet v (8+j) = (needed a.val.length v).right[j] := by
  obtain ⟨alg,tail,_,atByte⟩ := read env v
  have len : (header alg (needed a.val.length v).right.length).length = 8 := rfl
  rw [atByte,List.getElem?_append_right (by omega),len,Nat.add_sub_cancel_left,
    List.getElem?_append_left h,List.getElem?_eq_getElem h,Option.getD_some]

public theorem length_bit (env : Conditional.Environment d plan en q)
    (v : Supported d plan q a z) (j : Fin 16) :
    flag v (if j.val < 8 then 7 else 6) (j.val % 8) =
      (needed a.val.length v).right.length.testBit j.val := by
  obtain ⟨_,_,_,_,high,low⟩ := fields env v
  unfold flag
  split
  · rw [low,lo,UInt8.toNat_ofNat',Nat.testBit_mod_two_pow,decide_eq_true (by omega),
      Bool.true_and,Nat.mod_eq_of_lt (by omega)]
  rw [high,hi,UInt8.toNat_ofNat',Nat.testBit_mod_two_pow,decide_eq_true (by omega),
    Bool.true_and,show 256 = 2^8 by rfl,Nat.testBit_div_two_pow,show j.val%8+8 = j.val by omega]

/-- One input wire per length bit and one per in-range signature bit.
The resulting Packet works for any requested capacity, without filling
unused bytes or assuming a fixed signature length. -/
public theorem packet (env : Conditional.Environment d plan en q)
    (src : Supported d plan q a z → Bits) (capacity : Nat)
    (lengths : ∀ j : Fin 2, ∀ b : Fin 8, ∃ i, ∀ v, wire (src v) i = flag v (6+j.val) b.val)
    (data : ∀ j : Fin 2048, ∀ b : Fin 8, ∃ i, ∀ v, j.val < (needed a.val.length v).right.length →
      wire (src v) i = flag v (8+j.val) b.val) :
    Packet src capacity (fun v => (needed a.val.length v).right) := by
  constructor
  · intro j
    obtain ⟨i,h⟩ := lengths ⟨if j.val < 8 then 1 else 0,by split <;> decide⟩ ⟨j.val%8,by omega⟩
    refine ⟨i,fun v => (h v).trans ?_⟩
    dsimp only
    rw [show 6+(if j.val < 8 then 1 else 0) = (if j.val < 8 then 7 else 6) by split <;> rfl]
    exact length_bit env v j
  intro j b
  by_cases small : j.val < 2048
  · obtain ⟨i,copy⟩ := data ⟨j.val,small⟩ b
    refine ⟨i,?_⟩
    intro v h
    exact (copy v h).trans (congrArg (fun x : UInt8 => x.toNat.testBit b.val)
      (right_byte env v j.val h))
  exact ⟨0,fun v h => (small (Nat.lt_of_lt_of_le h (terminal_signature_length env v))).elim⟩

end TlsAuthentication.Foundations.Signatures.Order.SignPacket
