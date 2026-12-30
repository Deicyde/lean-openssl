module

public import TlsAuthentication.Foundations.CaExecInput
public import TlsAuthentication.Foundations.OfferRead
import all TlsAuthentication.Foundations.GeneratorProbeWire
import all TlsAuthentication.Foundations.OfferReplay
import all TlsAuthentication.Foundations.OfferPrice
import all TlsAuthentication.Foundations.OfferMask
import all TlsAuthentication.Foundations.DrawScript
import all TlsAuthentication.Foundations.DrawOracle
import all TlsAuthentication.Foundations.ShareCasesReplay

/-!
# Reading the generator game's auxiliary information and draw responses

Use the CA input decoder first, followed by the framed service tape.
The draw schedule gives the source and count of each requested block.
Decode the actual byte vectors from successful replies. A stopped
generator emits a failure bit and cannot supply a complete schedule.
-/

namespace TlsAuthentication.Foundations.Generator.Machine
open Targets Circuit Recorder.Progress
open Origins.ShareCases (replay)
open Signatures.Order.ServiceRun (readOctets read_octets)

variable {Ω S : Type} {d : Deployment Ω S} {plan : ServicePlan S}
  {en : Enrollment Ω} {q : Resources} {u : Ω}

@[expose] public def readAux (bits : Bits) :
    Option (PublicInput × (Key → Option Bytes) × Bytes × Bits) := do
  let ((p,cred),data) ← Authority.Machine.readInputWithTail bits
  let (service,tail) ← readOctets data
  return (p,cred,service,tail)

public theorem read_aux (env : Conditional.Environment d plan en q)
    (hu : d.law.support u) (tail : Bits) :
    readAux (Probe.aux d plan en u ++ tail) =
      some (d.publicInput u,d.server.credential (d.initial u),serviceTape d plan u,tail) := by
  rw [Probe.aux,List.append_assoc,readAux,
    Authority.Machine.read_input_tail env.registry.handles hu]
  simp only [Bind.bind,Option.bind,read_octets,Pure.pure]
  rfl

@[expose] public def readReplies : List Request → Bits → Option (List Reply × Bits)
  | [], bits => some ([],bits)
  | q :: qs, true :: bits => do
    let (data,rest) ← readOctets bits
    let (later,tail) ← readReplies qs rest
    return ((q,data) :: later,tail)
  | _ :: _, _ => none

private theorem read_next (q : Request) (qs : List Request) (data : Bytes) (rest : Bits) :
    readReplies (q :: qs) (true :: (octets data ++ rest)) =
      (readReplies qs rest).map (fun result => ((q,data) :: result.1,result.2)) := by
  rw [readReplies,read_octets]
  simp only [Bind.bind,Option.bind,Pure.pure]
  cases readReplies qs rest <;> rfl

public theorem read_real (xs : List Reply) (tail : Bits) :
    readReplies (xs.map Prod.fst) (responses false [] (offerRow 1 xs) ++ tail) =
      some (xs,tail) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have cons : offerRow 1 (x :: xs) = ⟨1,x.1.1,x.1.2,x.2⟩ :: offerRow 1 xs := rfl
    rw [List.map_cons,cons,responses,List.append_assoc]
    simp only [answer,Bool.false_eq_true,↓reduceIte,List.drop_nil]
    rw [List.cons_append,read_next,ih]
    rfl

public theorem read_ideal (qs : List Request) (n : Nat) (tape : Bytes) :
    readReplies qs (masked (qs.map ticket) n tape) =
      if qs.length ≤ n then
        some (((replay tape (qs.map ticket)).map fun r => ((r.source,r.count),r.answer)),[])
      else none := by
  induction qs generalizing n tape with
  | nil => simp [masked,responses,readReplies,replay]
  | cons q qs ih =>
    cases n with
    | zero =>
      simp only [List.length_cons,masked,List.take_zero,
        responses,List.nil_append,List.length_map,Nat.sub_zero,List.replicate_succ]
      rfl
    | succ n =>
      have step : masked ((q :: qs).map ticket) (n+1) tape =
          true :: (octets (tape.take q.2) ++ masked (qs.map ticket) n (tape.drop q.2)) := by
        simp only [masked,List.map_cons,List.take_succ_cons,responses,answer,↓reduceIte,
          ticket,List.length_cons,Nat.succ_sub_succ,List.cons_append,List.append_assoc]
      rw [step,read_next,ih,List.length_cons,List.map_cons,replay,List.map_cons]
      simp only [Nat.succ_le_succ_iff]
      split <;> rfl

end TlsAuthentication.Foundations.Generator.Machine
