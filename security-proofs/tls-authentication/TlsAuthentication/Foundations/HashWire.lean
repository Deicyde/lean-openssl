module

public import TlsAuthentication.Foundations.HashWireCost
public import TlsAuthentication.Foundations.TranscriptSelect

/-!
# One-query transcript player from three eligible network rounds

The query and both final fields see only the encoded challenge. All
three source circuits and all connections are fixed before sampling.
The replay preserves the actual data-dependent count in every field.
-/

namespace TlsAuthentication.Foundations.Origins.HashWire
open Targets Circuit Authority

public structure Source (l : Limits) where
  round : Round
  pins : List Nat
  price : round.size ≤ l.work
  allowed : Allowed pins

public structure Trial (l : Limits) where
  first : Source l
  client : Source l
  server : Source l

variable {l : Limits} {Ω S : Type} {d : Deployment Ω S}
  {plan : ServicePlan S} {en : Enrollment Ω} {q : Resources}

@[expose] public def Source.payload (s : Source l) (bs : Bytes) : Bytes :=
  Oracle.payload (gates (Exact.tape s.pins (octets bs)) s.round.code) s.round

@[expose] public def Source.wired (s : Source l) : Round := compile s.pins s.round

public theorem Source.correct (s : Source l) (bs : Bytes) :
    Oracle.payload (gates (octets bs) s.wired.code) s.wired = s.payload bs :=
  compile_payload _ _ _

public theorem Source.size (s : Source l) : s.wired.size ≤ 6*l.work :=
  Nat.le_trans (compile_size s.allowed s.round) (Nat.mul_le_mul_left 6 s.price)

@[expose] public def Trial.player (t : Trial l) : Oracle.Player :=
  ⟨[⟨t.first.wired, TranscriptReplay.empty⟩],⟨t.client.wired,t.server.wired⟩⟩

public theorem Trial.eligible (t : Trial d.limits) (cost : Adequate d plan en q) :
    Oracle.Eligible (q.limits 1) t.player := by
  have a := t.first.size
  have b := t.client.size
  have c := t.server.size
  have room := cost.size.network
  have low := cost.traffic
  have paid := Nat.le_trans (Nat.mul_le_mul_left q.endpoint
    (Nat.succ_le_succ cost.depth)) cost.simulation
  have empty : TranscriptReplay.empty.size = 26 := by decide +kernel
  refine ⟨Nat.le_refl _,?_⟩
  change (t.first.wired.size + TranscriptReplay.empty.size + 0) +
    (t.client.wired.size + t.server.wired.size) ≤ q.work
  omega

public theorem Trial.fields (t : Trial l) (bs : Bytes) :
    let result := Oracle.run t.player (octets bs) (fun _ q => (q.left, [])) []
    result.1 = t.first.payload bs ∧ result.2.left = t.client.payload bs ∧
      result.2.right = t.server.payload bs := by
  simp only [player,Oracle.run,List.foldl_cons,List.foldl_nil,List.append_nil,Oracle.eval]
  exact ⟨t.first.correct bs,t.client.correct bs,t.server.correct bs⟩

public theorem Trial.win (t : Trial l) {bs : Bytes}
    (valid : TranscriptReplay.Represents bs
      ⟨t.first.payload bs,t.client.payload bs,t.server.payload bs⟩) :
    TranscriptHash.Win bs t.player := by
  obtain ⟨a,b,c⟩ := t.fields bs
  exact valid t.player a b c

end TlsAuthentication.Foundations.Origins.HashWire
