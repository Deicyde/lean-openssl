module

public import TlsAuthentication.Foundations.CaExecReduction
public import TlsAuthentication.Foundations.CaBinRaw
public import TlsAuthentication.Foundations.CaBinCount
import all TlsAuthentication.Foundations.Randomness

/-! # Recover a raw certificate without making a path decision

The certificate is replayed from the public CA packet and the fixed
independent advice. From the plaintext, only vector lengths are needed
to return a field. The proof assigns each winning field to one position.
An eligible program at this position never receives the assignment.
-/

namespace TlsAuthentication.Foundations.Authority.Machine
open Targets Composition Experiment Circuit Spec.TlsConn Signatures.Order BitsTest
open Cut (Source rawFields Candidate Large binSlots binUpper binAt binLocator)
variable {Ω S : Type} {d : Deployment Ω S} {plan : ServicePlan S} {en : Enrollment Ω}
  {q : Resources} {u : Ω} {a : d.Attacker} {z : Advice d} {r : Recorder}
  {i depth base count : Nat} {e : Advantages} {raw body : Bytes} {key : Key}


/-- Static selection of a field in the replayed list of TLS vectors. -/
public structure Layout (d : Deployment Ω S) (plan : ServicePlan S) (q : Resources)
    (a : d.Attacker) (z : Advice d) where
  slots : Nat
  width : Nat → Nat
  lookup : List Bytes → Nat → Option Bytes
  short (i : Nat) : width i ≤ 16384
  cover : ∀ u body key, d.law.support u → Source d plan q a z u body key →
    ∀ raw ∈ rawFields body, ∃ i, i < slots ∧
      lookup (rawFields body) i = some raw ∧ raw.length ≤ width i

public theorem bin_short (i : Nat) : binUpper (binAt i).1 ≤ 16384 := by
  have h : 2^((binAt i).1+1) ≤ 2^14 :=
    Nat.pow_le_pow_right (by decide) (Cut.bin_valid i).1
  unfold binUpper
  omega

@[expose] public def bins (env : Conditional.Environment d plan en q)
    (a : d.Attacker) (z : Advice d) : Layout d plan q a z where
  slots := binSlots
  width i := binUpper (binAt i).1
  lookup := binLocator
  short := bin_short
  cover := by
    intro u body key hu src raw mem
    obtain ⟨size,pos⟩ := Cut.source_size env hu src
    obtain ⟨i,lt,read,_,hi⟩ := Cut.bin_locator size pos mem
    exact ⟨i,lt,read,hi⟩

variable {L : Layout d plan q a z}

@[expose] public def Layout.recover (L : Layout d plan q a z) (signWidth i : Nat)
    (input : Bits) : Bytes :=
  let body := certificate d.address d.limits plan d.server.sign a.val signWidth z.1 z.2 input
  (L.lookup (rawFields (body.getD [])) i).getD []

public theorem Layout.read (L : Layout d plan q a z) (env : Conditional.Environment d plan en q)
    (hu : d.law.support u) (src : Source d plan q a z u body key)
    (found : L.lookup (rawFields body) i = some raw) :
    L.recover en.signWidth i (authorityInput d.game en.book u) = raw := by
  obtain ⟨fixed,_,view,done,yes,last,t,b,w,cap,rfl⟩ := src.delivered
  rw [Layout.recover,certificate_eq env hu fixed done yes cap]
  exact congrArg (fun r : Option Bytes => r.getD []) found

/-- This event is measured on the original CA challenge law. -/
@[expose] public def Field (L : Layout d plan q a z) (en : Enrollment Ω) (i : Nat) (u : Ω) :=
  let raw := L.recover en.signWidth i (authorityInput d.game en.book u)
  Candidate d plan en q a z u raw ∧ raw.length ≤ L.width i

public theorem located (L : Layout d plan q a z) (env : Conditional.Environment d plan en q)
    (hit : Candidate d plan en q a z u raw) : ∃ i, i < L.slots ∧ Field L en i u := by
  have saved := hit
  obtain ⟨v,body,key,hv,eq,src,rfl⟩ := hit
  obtain ⟨i,lt,read,hi⟩ := L.cover v body key hv src _ (Cut.source_fields env hv src).1
  refine ⟨i,lt,?_⟩
  unfold Field
  rw [← eq,L.read env hv src read]
  exact ⟨saved,hi⟩

end TlsAuthentication.Foundations.Authority.Machine
