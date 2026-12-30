module

public import TlsAuthentication.Foundations.SignLocateColumns
public import TlsAuthentication.Foundations.SignLocateKey
import all TlsAuthentication.Foundations.SignBitsFields
import all TlsAuthentication.Foundations.SignOnlineColumns
import all TlsAuthentication.Foundations.SignStageSplit
import all TlsAuthentication.Foundations.SignRunHead
import all TlsAuthentication.Foundations.SignStageHybrid
import all TlsAuthentication.Foundations.CaSourceCost

/-! # An oracle answer from the decrypted stream, key selection and hashing -/

namespace TlsAuthentication.Foundations.Signatures.Order.SignPacket
open Targets Circuit Online BitsTest Authority.Lookup
open Observed (merge_reads read_bit constant_bit)
open Authority.Machine (compute_suffix)

variable {Ω S A : Type} {d : Deployment Ω S} {plan : ServicePlan S} {en : Enrollment Ω}
  {q : Resources} {a : d.Attacker} {z : Advice d} {depth w k : Nat}
  {row : A → Supported d plan q a z} {input src : A → Bits} {base tail : Code}
  {f g : A → Nat} {want : A → Bool} {check : A → Prop}

open Authority.Packet.Fragments (fee)
open Observed (Measured MeasuredHead columns restrict Resolves publicAt Priced Asked Answered)

open Observed (count questionBill answerBill stage_answer)
variable {price : Nat}

@[expose] public noncomputable def publicSlot (u : Supported d plan q a z) :=
  publishedSlot (d.publicInput u.val).publicCertificates
    ((d.publicInput u.val).directory.map Grant.certificateIndex)
    (stream u).certificate.body.items

public theorem public_resolves (env : Conditional.Environment d plan en q) :
    Resolves (publicAt row) q (needed a.val.length ∘ row) (publicSlot ∘ row) := by
  intro u _
  change publicSlot (row u) ≤ _ ∧ Source.keyAt _ (publicSlot (row u)) = _
  rw [publicSlot,← selected_public env (row u)]
  exact selected_bound env (row u)

/-- The output circuits are fully constructed from the same computation.
Each half is charged independently even though its prefix is identical. -/
public theorem answer_at (env : Conditional.Environment d plan en q)
    (room : price + gatesFor 29 * Observed.count q.endpoint ≤ q.endpoint*q.endpoint)
    (back : price + gatesFor 29 * (16 + 8 * 2048) ≤ q.endpoint*q.endpoint)
    (paid : fee base ≤ price)
    (seen : Located row (fun u => gates (live a.val.length (row u)) base))
    (key : Resolves (publicAt row) q (needed a.val.length ∘ row) f)
    (ready : Simple (fun u => gates (live a.val.length (row u)) base)
      (remainingFields row f) 29) :
    Answered row (answerBill q.endpoint 29 price) := by
  obtain ⟨head,body⟩ := terminal_columns env seen ready
  exact stage_answer env room back ⟨f,key,base,paid,head⟩ ⟨base,paid,body⟩

public theorem calibrated_answer_room :
    1705*2^40 + gatesFor 29 * Observed.count Calibration.resources.endpoint ≤
        Calibration.resources.endpoint * Calibration.resources.endpoint ∧
    1705*2^40 + gatesFor 29 * (16 + 8 * 2048) ≤
        Calibration.resources.endpoint * Calibration.resources.endpoint := by
  decide +kernel

public theorem calibrated_total (network : d.limits = Calibration.network) :
    d.limits.rounds * questionBill Calibration.resources.endpoint 29 (677*2^40) +
      answerBill Calibration.resources.endpoint 29 (1705*2^40) ≤ Calibration.resources.work := by
  rw [network]
  decide +kernel

/-- Measuring only the part of the answer left after the address
computation. The key number may be any verified alias of the leaf. -/
@[expose] public def Suffix (row : A → Supported d plan q a z) (first : Code) :=
  ∃ (extra : Code) (idx : A → Nat), fee extra ≤ 1024*2^40 ∧
    Resolves (publicAt row) q (needed a.val.length ∘ row) idx ∧
    Simple (fun u => gates (live a.val.length (row u)) (first ++ extra))
      (remainingFields row idx) 29

@[expose] public def Recovered (row : A → Supported d plan q a z) :=
  ∃ first : Code, fee first ≤ 677*2^40 ∧
    Material row (fun u => gates (live a.val.length (row u)) first) ∧
    ∀ rest : Code, fee (first ++ rest) ≤ 681*2^40 →
      Located row (fun u => gates (live a.val.length (row u)) (first ++ rest)) →
      Suffix row (first ++ rest)

variable {rows : A → Supported d plan Calibration.resources a z}

public theorem recovered_answer (env : Conditional.Environment d plan en Calibration.resources)
    (build : Recovered rows) :
    Answered rows (answerBill Calibration.resources.endpoint 29 (1705*2^40)) := by
  obtain ⟨first,fee1,material,finish⟩ := build
  obtain ⟨rest,paid,seen⟩ := locate_priced (input := live a.val.length ∘ rows) env
    (fun u => live_size env _ (rows u)) fee1 material
  obtain ⟨extra,idx,cheap,key,ready⟩ := finish rest paid seen
  refine answer_at env calibrated_answer_room.1 calibrated_answer_room.2 ?_ (seen.keep extra) key ready
  rw [Authority.Packet.Fragments.fee_append]
  omega

end TlsAuthentication.Foundations.Signatures.Order.SignPacket
