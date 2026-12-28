module

public import TlsAuthentication.Foundations.SignGeneralDialogue
public import TlsAuthentication.Foundations.SignatureInput
import all TlsAuthentication.Foundations.ReplayServerStep
import all TlsAuthentication.Foundations.Service
import all tls.Wire
import all tls.Wire.Presentation
import all tls.Messages.Session

/-! # Public service simulation from oracle replies

The two executions may have different credentials, enrollment seeds and
signing coins. Matching an answer fixes the emitted ciphertext even
when the actual private history entries differ.
-/

namespace TlsAuthentication.Foundations.Signatures.Order
open Targets Experiment Service Circuit Spec.TlsConn Spec.TlsClient Spec.Tlsext

public structure Visible {S : Type} (srv : Server S) (plan : ServicePlan S) (s u : S) : Prop where
  profile : plan.profile s = plan.profile u
  ephemeral : ∀ i, i < plan.slots → srv.ephemeral s i = srv.ephemeral u i
  slots : ∀ i, i < plan.slots → plan.slot s i = plan.slot u i

variable {Ω S A : Type} {srv : Server S} {plan : ServicePlan S} {s u s' u' : S}
  {slot : Slot} {d : Draft} {id : Nat} {packet reply reply' : Bytes} {log log' : History}


public theorem Visible.question_eq (rel : Visible srv plan s u) :
    question srv plan s id packet = question srv plan u id packet := by
  by_cases hi : id < plan.slots
  · have reads : Reads srv plan s id packet ↔ Reads srv plan u id packet := by
      simp only [Reads,prepared,rel.slots id hi,rel.profile,rel.ephemeral id hi]
    by_cases ok : Reads srv plan s id packet
    · rw [question,question,ite_eq_left ok,ite_eq_left (reads.mp ok)]
      simp only [prepared,rel.slots id hi,rel.profile,rel.ephemeral id hi]
    rw [question,question,ite_eq_right ok,ite_eq_right (mt reads.mpr ok)]
  · simp only [question,Reads,hi,false_and,ite_false]

private theorem output_eq {x y : Bytes} (h : octets x = octets y) : x = y := by
  apply (ReplayInput.octetList (x := x) (y := y) (a := []) (b := []) ?_).1
  rw [h]
  intro i
  rfl

public theorem disclose_eq {p p' : PublicInput} {k : Key} {x y : Option Bytes}
    (h : (disclose p k x).2 = (disclose p' k y).2) : x = y := by
  cases x <;> cases y <;> simp only [disclose,List.cons.injEq, reduceCtorEq] at h
  · rfl
  · cases h.1
  · cases h.1
  exact congrArg some (output_eq h.2)

private theorem emitted {offer : ClientHello} {hello : Incoming} {suite : Spec.Tls13.Suite}
    {shared coins output : Bytes}
    (h : Emit srv s id slot d offer hello suite shared coins output reply log) :
    response log = true :: octets output ∧
      ∃ e, Emit srv s id slot d offer hello suite shared [] output reply e := by
  obtain ⟨cv,sig,fin,raw,v,ends,k,st,out,len,alg,enc,parse,ver,mac,frags,sealed,equal,rfl⟩ := h
  refine ⟨?_,_,cv,sig,fin,raw,v,ends,k,st,out,len,alg,enc,parse,ver,mac,frags,sealed,equal,rfl⟩
  exact congrArg (fun b => true :: octets b) out

public theorem Visible.send (rel : Visible srv plan s u) (hi : id < plan.slots)
    (x : plan.Send srv s id slot d reply log) (y : plan.Send srv u id slot d reply' log')
    (answers : response log = response log') : reply = reply' := by
  unfold ServicePlan.Send at x y
  dsimp only at x y
  rw [rel.ephemeral id hi, rel.profile] at x
  obtain ⟨_, _, offer, client, sel, x⟩ := x
  obtain ⟨_, _, other, entry, sel', y⟩ := y
  obtain ⟨rfl, rfl⟩ := ReplayServer.selected_unique sel sel'
  split at x
  · rename_i no
    rw [no] at y
    exact x.1.trans y.1.symm
  rename_i someShare
  rw [someShare] at y
  dsimp only at y
  split at x
  · rename_i retry
    rw [ite_eq_left retry] at y
    exact x.1.trans y.1.symm
  rename_i regular
  rw [ite_eq_right regular] at y
  obtain ⟨suite, neg, x⟩ := x
  obtain ⟨other, neg', y⟩ := y
  obtain rfl := ReplayServer.negotiated_unique neg neg'
  split at x
  · split at y
    · exact x.1.trans y.1.symm
    · rw [x.2,(emitted y).1,show response [] = [false] from rfl] at answers
      cases answers
  obtain ⟨rx,_,ex⟩ := emitted x
  split at y
  · rw [y.2,rx,show response [] = [false] from rfl] at answers
    cases answers
  obtain ⟨ry,_,ey⟩ := emitted y
  rw [rx,ry] at answers
  obtain rfl := output_eq (List.cons.inj answers).2
  exact (ReplayServer.emit_unique ex ey).1

/-- One receive preserves the fields needed by every continuation. -/
public theorem Visible.step (rel : Visible srv plan s u)
    (x : plan.Step srv s id packet s' reply log)
    (y : plan.Step srv u id packet u' reply' log')
    (answers : response log = response log') :
    reply = reply' ∧ Visible srv plan s' u' := by
  unfold ServicePlan.Step at x y
  have active : (id < plan.slots ∧ (plan.slot s id).consumed = false) ↔
      (id < plan.slots ∧ (plan.slot u id).consumed = false) :=
    ⟨fun h => ⟨h.1, by rw [← rel.slots id h.1, h.2]⟩,
     fun h => ⟨h.1, by rw [rel.slots id h.1, h.2]⟩⟩
  split at x
  · rename_i running
    rw [ite_eq_left (active.mp running)] at y
    obtain ⟨prof, cred, eph, coins, slots, x⟩ := x
    obtain ⟨prof', cred', eph', coins', slots', y⟩ := y
    rw [rel.profile, rel.slots id running.1] at x
    have result : reply = reply' ∧ plan.slot s' id = plan.slot u' id := by
      split at x
      · rename_i eq
        rw [eq] at y
        exact ⟨x.1.trans y.1.symm, x.2.2.trans y.2.2.symm⟩
      · rename_i eq
        rw [eq] at y
        exact ⟨x.1.trans y.1.symm, x.2.2.trans y.2.2.symm⟩
      · rename_i eq
        rw [eq] at y
        exact ⟨x.2.1.trans y.2.1.symm, x.2.2.2.trans y.2.2.2.symm⟩
      · rename_i eq
        rw [eq] at y
        have same := rel.send running.1 x.2 y.2 answers
        exact ⟨same, x.1.trans y.1.symm⟩
    refine ⟨result.1, prof.trans (rel.profile.trans prof'.symm),
      ?_, ?_⟩
    · intro i hi
      rw [eph, eph', rel.ephemeral i hi]
    · intro i hi
      by_cases e : i = id
      · exact e.symm ▸ result.2
      rw [slots i e, slots' i e, rel.slots i hi]
  · rename_i stopped
    rw [ite_eq_right (mt active.mpr stopped)] at y
    obtain ⟨rfl, rfl, rfl⟩ := x
    obtain ⟨rfl, rfl, rfl⟩ := y
    exact ⟨rfl, rel⟩


end TlsAuthentication.Foundations.Signatures.Order
