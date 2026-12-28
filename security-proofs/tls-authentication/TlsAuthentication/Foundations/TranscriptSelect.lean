module

public import TlsAuthentication.Foundations.TranscriptPacket
public import TlsAuthentication.Foundations.DrawDictionaryCost
import all TlsAuthentication.Foundations.GeneratorMatchWire
import all TlsAuthentication.Foundations.ReplayInputBits

/-!
# One transcript player for a finite family of already observed events

There need not be a unique history for a given first random. Selection
is made once for each input, before receiving the challenge. Only the
public 32-byte value goes to the circuit. Both instructions are charged.
-/

namespace TlsAuthentication.Foundations.Origins.TranscriptReplay
open Targets Circuit Composition Oracle Generator
open scoped Classical

/-- The exact three byte strings observed by the transcript game. -/
public structure Fields where
  first : Bytes
  client : Bytes
  server : Bytes

@[expose] public def Represents (bs : Bytes) (fields : Fields) : Prop :=
  ∀ p : Oracle.Player,
    let result := Oracle.run p (octets bs) (fun _ q => (q.left, [])) []
    result.1 = fields.first → result.2.left = fields.client →
    result.2.right = fields.server → TranscriptHash.Win bs p

@[expose] public noncomputable def select (witness : Bytes → Fields → Prop) (bs : Bytes) : Fields :=
  if h : ∃ f, witness bs f then h.choose else ⟨[],[],[]⟩

public theorem select_spec {witness : Bytes → Fields → Prop} {bs : Bytes}
    (has : ∃ f, witness bs f) : witness bs (select witness bs) := by
  rw [select,dite_eq_left has]
  exact has.choose_spec

variable {Ω : Type} {law : Law Ω} {N : Ω → Bytes} {P : Ω → Prop} {F : Bytes → Fields}

@[expose] public noncomputable def input (P : Ω → Prop) (N : Ω → Bytes) (u : Ω) : Bits :=
  if P u then octets (N u) else []

@[expose] public noncomputable def peak (law : Law Ω) (P : Ω → Prop) (N : Ω → Bytes)
    (f : Bytes → Bytes) : Nat :=
  (law.weights.map fun u => if P u.1 then (f (N u.1)).length else 0).foldr max 0

private theorem maximum {n : Nat} {l : List Nat} (mem : n ∈ l) : n ≤ l.foldr max 0 := by
  induction l with
  | nil => contradiction
  | cons x l ih =>
    rcases List.mem_cons.mp mem with eq | tail
    · rw [eq]; exact Nat.le_max_left _ _
    exact Nat.le_trans (ih tail) (Nat.le_max_right _ _)

private theorem length_le {u : Ω} (hu : law.support u) (ok : P u) (f : Bytes → Bytes) :
    (f (N u)).length ≤ peak law P N f := by
  obtain ⟨weight,mem,_⟩ := hu
  exact maximum (List.mem_map.mpr ⟨(u,weight),mem,by simp only [ite_eq_left ok]⟩)

@[expose] public noncomputable def cost (law : Law Ω) (P : Ω → Prop) (N : Ω → Bytes)
    (f : Bytes → Bytes) :=
  Packet.cost 269 (peak law P N f) (Packed.keys law (input P N) P).length

private theorem packet (len : ∀ u, law.support u → P u → (N u).length = 32) (f : Bytes → Bytes) :
    ∃ c : Round, c.size ≤ cost law P N f ∧
      ∀ u, law.support u → P u → payload (gates (octets (N u)) c.code) c = f (N u) := by
  have fit (u : Ω) (hu : law.support u) : (input P N u).length ≤ 269 := by
    unfold input
    split
    · rename_i yes
      rw [Match.length32 _ (len u hu yes)]
      exact Nat.le_refl _
    · exact Nat.zero_le _
  have stable (u v : Ω) (_ : law.support u) (_ : law.support v)
      (same : ∀ j, wire (input P N u) j = wire (input P N v) j) (x : P u) (y : P v) :
      f (N u) = f (N v) := by
    simp only [input,ite_eq_left x,ite_eq_left y] at same
    exact congrArg f (ReplayInput.octetList (a := []) (b := []) (x := N u) (y := N v)
      (by rw [List.append_nil,List.append_nil]; exact same)).1
  obtain ⟨c,bill,ok⟩ := Packet.select (out := fun u => f (N u)) fit
    (fun _ hu hp => length_le hu hp f) stable
  refine ⟨c,bill,?_⟩
  intro u hu hp
  simpa only [input,ite_eq_left hp] using ok u hu hp

@[expose] public def empty : Round := ⟨[],#v[0,0,0],[],[],[]⟩

@[expose] public noncomputable def work (law : Law Ω) (P : Ω → Prop) (N : Ω → Bytes)
    (F : Bytes → Fields) :=
  cost law P N (fun bs => (F bs).first) + empty.size +
    (cost law P N (fun bs => (F bs).client) + cost law P N (fun bs => (F bs).server))

public theorem compile (len : ∀ u, law.support u → P u → (N u).length = 32)
    (valid : ∀ u, law.support u → P u → Represents (N u) (F (N u))) :
    ∃ p, Oracle.Eligible ⟨work law P N F,1,0⟩ p ∧
      ∀ u, law.support u → P u → TranscriptHash.Win (N u) p := by
  obtain ⟨a,ac,ha⟩ := packet len (fun bs => (F bs).first)
  obtain ⟨b,bc,hb⟩ := packet len (fun bs => (F bs).client)
  obtain ⟨c,cc,hc⟩ := packet len (fun bs => (F bs).server)
  let p : Oracle.Player := ⟨[⟨a,empty⟩],⟨b,c⟩⟩
  refine ⟨p,⟨Nat.le_refl _,?_⟩,?_⟩
  · change (a.size + empty.size + 0) + (b.size + c.size) ≤ _
    rw [Nat.add_zero]
    exact Nat.add_le_add (Nat.add_le_add_right ac _) (Nat.add_le_add bc cc)
  · intro u hu hp
    have ok := valid u hu hp p
    simp only [p,Oracle.run,List.foldl_cons,List.foldl_nil,List.append_nil,Oracle.eval] at ok
    exact ok (ha u hu hp) (hb u hu hp) (hc u hu hp)

end TlsAuthentication.Foundations.Origins.TranscriptReplay
