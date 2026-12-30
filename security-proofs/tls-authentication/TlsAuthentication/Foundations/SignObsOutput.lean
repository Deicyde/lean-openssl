module

public import TlsAuthentication.Foundations.SignObsInput
public import TlsAuthentication.Foundations.DriverDecode
import all TlsAuthentication.Foundations.SignObsPlan
import all TlsAuthentication.Foundations.SignSourceAlias
import all TlsAuthentication.Foundations.SignGeneralPolicy
import all TlsAuthentication.Foundations.SignSynthesisRound
import all TlsAuthentication.Foundations.SignOnline
import all TlsAuthentication.Foundations.SignBitsFields
import all TlsAuthentication.Foundations.SignObsCompile
import all TlsAuthentication.Foundations.SignatureBound
import all TlsAuthentication.Signature
import all TlsAuthentication.Targets.Game
import all tls.Messages.Authentication
import all tls.Messages.Validation
import all tls.Messages.Extensions
import all tls.Wire.Presentation

/-! # Terminal answer on the signing-game tape

Use the public decoder and replay the client from its actual inputs.
Only the key must agree with the original handle. The verifier's two
decoding steps fix both the scheme and every signature byte.
-/

namespace TlsAuthentication.Foundations.Signatures.Order.Observed
open Targets Circuit Authority.Lookup BitsTest
open Online (Supported live needed)

variable {Ω S : Type} {d : Deployment Ω S} {plan : ServicePlan S} {en : Enrollment Ω}
  {q : Resources} {a : d.Attacker} {z : Advice d} {depth base width : Nat}

variable {A : Type} {src : A → Bits} {m : A → Oracle.Move} {idx : A → Nat} {code : Code}

variable {row : A → Supported d plan q a z} {i : Nat}
open Composition Experiment Targets.Recorder

open Spec.TlsConn Spec.TlsClient Spec.Tlsext Spec.Tlsext.Presentation

@[expose] public def extractAnswer (p : PublicInput) (w : Accepted) : Oracle.Move :=
  match decodeField SignatureScheme w.2.2.body.items with
  | .error _ => idle
  | .ok (alg,rest) =>
    match decodeWhole opaque<0..2^16-1> rest with
    | .error _ => idle
    | .ok sig => ⟨tag alg,firstKey p w.1,w.2.1,sig.items⟩

@[expose] public def select (p : PublicInput) : Option Accepted → Oracle.Move
  | none => idle
  | some w => extractAnswer p w

@[expose] public def result (addr : Vector UInt8 4) (l : Limits)
    (plan : ServicePlan S) (program : Program) (tape : Bytes) (grid : Grid l)
    (bits : Bits) : Oracle.Move :=
  match ServiceRun.readPublic bits with
  | none => idle
  | some p =>
    select p (payload addr l plan program tape grid p bits)

public theorem result_exact (env : Conditional.Environment d plan en q)
    (u : Supported d plan q a z) :
    let m := result d.address d.limits plan a.val z.1 z.2 (live a.val.length u)
    let n := needed a.val.length u
    m.index ≤ q.endpoint ∧ Source.Same (d.publicInput u.val) m n ∧ m.right = n.right := by
  have read := ServiceRun.read_live env a.val.length u
  obtain ⟨ω,hw,hit⟩ := u
  have cell := hit
  obtain ⟨adv,_,x,run,yes,_,last,t,b,w,cap,allow,_⟩ := hit
  have recd : Recorded d plan a z ω x w := ⟨hw,adv,run,yes,last,t,b,cap⟩
  have copy := policy_final env recd allow
  obtain ⟨entry,mem,_,key,_⟩ := allow
  obtain ⟨bound,lookup⟩ := lookup_first ⟨entry,mem,key⟩
  obtain ⟨cv,parsed,_⟩ := accepts_of_evidence cap.2.2.2.2.2.2.2
  obtain ⟨alg,sig⟩ := copy.2.2 cv parsed
  obtain ⟨rest,one,two⟩ := parsed
  dsimp only
  rw [result,read]
  dsimp only
  rw [needed,live,Synthesis.tape_eq _ cell run,payload_actual env hw adv run yes cap,select]
  simp only [extractAnswer,one,two]
  exact ⟨Nat.le_trans (Nat.le_of_lt bound) (directory_length env.cost hw),
    ⟨alg.symm,.inr ⟨lookup.trans (Source.keyAt_eq.mpr copy.1).symm,.inr copy.2.1.symm⟩⟩,
    sig.symm⟩

@[expose] public noncomputable def outputs (row : A → Supported d plan q a z) :=
  result d.address d.limits plan a.val z.1 z.2 ∘ live a.val.length ∘ row

public theorem output_head (env : Conditional.Environment d plan en q)
    (easy : Testable depth base (live a.val.length ∘ row) (controls q (outputs row))) :
    Head row a.val.length depth base := by
  refine ⟨fun u => (outputs row u).index,?_,
    ServiceRun.transfer (m := outputs row) (n := needed a.val.length ∘ row)
      (p := publicAt row) (fun u => (result_exact env (row u)).2.1) easy⟩
  intro u active
  have ok := result_exact env (row u)
  exact ⟨ok.1,(ok.2.1.2.resolve_left active).1⟩

public theorem output_body (env : Conditional.Environment d plan en q)
    (easy : Testable depth base (live a.val.length ∘ row) (right 2048 (outputs row))) :
    Body row depth base := by
  have eq : (fun u => (outputs row u).right) =
      (fun u => ((needed a.val.length ∘ row) u).right) :=
    funext fun u => (result_exact env (row u)).2.2
  unfold Body right
  rw [← eq]
  exact easy

end TlsAuthentication.Foundations.Signatures.Order.Observed
