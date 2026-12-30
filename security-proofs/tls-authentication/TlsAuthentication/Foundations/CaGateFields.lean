module

public import TlsAuthentication.Foundations.CaGateUniform
import all TlsAuthentication.Foundations.CaBinAnswer
import all TlsAuthentication.Foundations.CaExecRun
import all TlsAuthentication.Foundations.CaPathCapture
import all TlsAuthentication.Foundations.Randomness

/-! # Raw field answers computed without access to a service plan

An input can have several preimages under the CA view. Choose one that
has an accepted flight with the fixed advice. Only the proof chooses a
preimage. The actual algorithm reads the same challenge for every preimage.
-/

namespace TlsAuthentication.Foundations.Authority.Machine
open Targets Composition Experiment Circuit Spec.TlsConn Spec.Tlsext Signatures.Order
open BitsTest
open Cut (binAt)
variable {Ω S : Type} {d : Deployment Ω S} {plan : ServicePlan S} {en : Enrollment Ω}
  {q : Resources} {a : d.Attacker} {z : Advice d} {codes : Components}
  {r : Recorder} {i depth base count : Nat} {e : Advantages}
  {L : Layout d plan q a z} {P : Ω → Prop}

@[expose] public def readField (addr : Vector UInt8 4) (l : Limits)
    (codes : Components) (slots : Nat) (program : Program) (width : Nat)
    (tape : Bytes) (grid : Observed.Grid l) (lookup : List Bytes → Nat → Option Bytes)
    (i : Nat) (input : Bits) : Bytes :=
  let body := certificateWith addr l (codes.step slots) program width tape grid input
  (lookup (Cut.rawFields (body.getD [])) i).getD []

@[expose] public def result (codes : Components) (u : FieldRow L en i P) : Bytes :=
  readField d.address d.limits codes plan.slots a.val en.signWidth z.1 z.2 L.lookup i
    (ChallengeBits u)

public theorem Uniform.field (ok : Uniform d plan en codes)
    (env : Conditional.Environment d plan en q) (u : FieldRow L en i P) :
    result codes u = AnswerBytes u := by
  obtain ⟨v,body,key,hv,same,src,_⟩ := u.property.2.1.1
  have recovered := ok.certificate env hv src
  obtain ⟨fixed,_,_,done,yes,_,_,_,_,cap,rfl⟩ := src.delivered
  unfold result readField AnswerBytes Layout.recover ChallengeBits
  rw [← same,recovered,certificate_eq env hv fixed done yes cap]

public theorem Uniform.columns (ok : Uniform d plan en codes)
    (env : Conditional.Environment d plan en q) :
    bytes (L.width i) (fun u : FieldRow L en i P => result codes u) =
      bytes (L.width i) AnswerBytes := by
  rw [show (fun u : FieldRow L en i P => result codes u) = AnswerBytes from
    funext (ok.field env)]

public theorem Uniform.player (ok : Uniform d plan en codes)
    (env : Conditional.Environment d plan en q)
    (paid : Affordable q (L.width i) depth base)
    (fields : Testable depth base (fun u : FieldRow L en i P => ChallengeBits u)
      (bytes (L.width i) (result codes))) :
    ∃ player, Oracle.Eligible (q.limits 0) player ∧
      ∀ u, d.law.support u → Field L en i u → P u → Cut.Wins d en player u := by
  rw [ok.columns env] at fields
  exact raw_player env (fun h => difficult_iff.mp (h depth base paid) fields)

end TlsAuthentication.Foundations.Authority.Machine
