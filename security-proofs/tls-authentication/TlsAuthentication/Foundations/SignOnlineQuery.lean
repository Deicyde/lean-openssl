module

public import TlsAuthentication.Foundations.SignOnlineFeed
import all TlsAuthentication.Foundations.AlignDigest
import all TlsAuthentication.Foundations.Service
import all TlsAuthentication.Foundations.SignGeneralQuestion
import all tls.Messages.Validation
import all tls.KeySchedule
import all tls.Messages.Session
import all tls.Wire
import all tls.Wire.Presentation

/-!
# Compact fields of actual online moves

The earlier oracle moves never transmit a right-hand message. They name
a directory handle and send at most the CertificateVerify context plus
a digest. This bound includes every allowed request that fails to sign.
-/

namespace TlsAuthentication.Foundations.Signatures.Order.Online
open Targets Targets.Recorder Circuit Composition Experiment Service
open Spec.TlsConn Spec.TlsClient Spec.Tlsext Spec.Tls13

variable {Ω S : Type} {d : Deployment Ω S} {plan : ServicePlan S} {en : Enrollment Ω}
  {q : Resources} {ω : Ω} {x : Observation} {a : d.Attacker} {z : Advice d}

@[expose] public def Compact (q : Resources) (m : Oracle.Move) :=
  m.tag < 8 ∧ m.index ≤ q.endpoint ∧ m.left.length ≤ 146 ∧ m.right = []

@[expose] public def marker : Bytes :=
  List.replicate 64 (0x20 : UInt8) ++ "TLS 1.3, server CertificateVerify".toUTF8.toList ++ [0]

public theorem marker_length : marker.length = 98 := by decide +kernel

@[expose] public def Format (xs : Bytes) :=
  xs = [] ∨ ∃ digest, xs = marker ++ digest ∧
    (digest.length = 32 ∨ digest.length = 48)

public theorem Format.length {xs : Bytes} (h : Format xs) :
    xs.length = 0 ∨ xs.length = 130 ∨ xs.length = 146 := by
  rcases h with rfl | ⟨d,rfl,hd⟩
  · exact .inl rfl
  rw [List.length_append,marker_length]
  omega

public theorem format_signed {suite : Suite} (h : Origins.KnownDigest suite) (bs : Bytes) :
    Format (signedContent (transcriptHash suite bs)) := by
  refine .inr ⟨transcriptHash suite bs,rfl,?_⟩
  rw [transcriptHash,Vector.length_toList]
  rcases h with h | h
  · rw [h]
    exact .inl rfl
  · rw [h]
    exact .inr rfl

private def Fits (q : Resources) (m : Oracle.Move) := Compact q m ∧ Format m.left

private theorem small (q : Resources) : Fits q idle :=
  ⟨⟨by decide,Nat.zero_le _,Nat.zero_le _,rfl⟩,.inl rfl⟩

private theorem handle_le (p : PublicInput) (k : Key) : handle p k ≤ p.directory.length := by
  unfold handle
  split
  · rename_i yes
    obtain ⟨g,lookup,_⟩ := yes.choose_spec
    exact Nat.le_of_lt ((List.getElem?_eq_some_iff.mp lookup).choose)
  · exact Nat.zero_le _

private theorem issued {p : PublicInput} {id : Nat} {slot : Slot} {tape : Bytes}
    {m : Oracle.Move} (dir : p.directory.length ≤ q.endpoint)
    (h : instruction plan p id slot tape = some m) : Fits q m := by
  unfold instruction at h
  split at h <;> try contradiction
  obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨⟨_,_⟩,_,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨suite,hs,h⟩ := Option.bind_eq_some_iff.mp h
  cases h
  refine ⟨⟨tag_small _,Nat.le_trans (handle_le _ _) dir,?_,rfl⟩,format_signed (Origins.selected_digest hs) _⟩
  apply (show ∀ bs, (signedContent (transcriptHash suite bs)).length ≤ 146 from
    fun bs => by have := (format_signed (Origins.selected_digest hs) bs).length; omega)

private theorem request (srv : Server S) (s : S) (id : Nat) (packet : Bytes)
    (dir : (plan.profile s).directory.length ≤ q.endpoint) :
    Fits q (question srv plan s id packet) := by
  unfold question
  split
  · cases h : instruction _ _ _ _ _ with
    | none => exact small q
    | some m => exact issued dir h
  · exact small q

private theorem calls_compact (env : Conditional.Environment d plan en q) (sc : Script)
    (s : S) (log : List (Call × Result))
    (dir : (plan.profile s).directory.length ≤ q.endpoint) :
    ∀ row ∈ rows d.server plan sc s log, Fits q row.1 := by
  induction sc generalizing s log with
  | stop => simp [rows]
  | client cmd next ih =>
    cases log with
    | nil => simp [rows]
    | cons pair log =>
      obtain ⟨call,r⟩ := pair
      rw [rows]
      split
      · intro row mem
        rw [List.mem_singleton.mp mem]
        exact small q
      · intro row mem
        rcases List.mem_cons.mp mem with rfl | later
        · exact small q
        · exact ih r s log dir row later
  | corrupt key next ih =>
    rw [rows]
    intro row mem
    rcases List.mem_cons.mp mem with rfl | later
    · simp only [disclose]
      split
      · exact ⟨⟨(by decide : 6 < 8),Nat.le_trans (handle_le _ _) dir,Nat.zero_le _,rfl⟩,.inl rfl⟩
      · exact small q
    · exact ih _ s log dir row later
  | server id packet next ih =>
    obtain ⟨s',reply,entries,recv⟩ :
        ∃ s' reply entries, d.server.receive s id packet = (s',reply,entries) :=
      ⟨_,_,_,rfl⟩
    have act := env.server.transition _ _ _ _ _ _ recv
    have profile : plan.profile s' = plan.profile s := by
      unfold ServicePlan.Step at act
      split at act
      · exact act.1
      · rw [act.1]
    rw [rows,recv]
    intro row mem
    rcases List.mem_cons.mp mem with rfl | later
    · exact request _ _ _ _ dir
    · exact ih reply s' log (profile ▸ dir) row later

public theorem shaped (env : Conditional.Environment d plan en q)
    (hw : d.law.support ω) (hit : Cell d plan (instrument actual) q a z ω)
    (run : execute (spec d.address) (d.game.sample a ω).input = .done x)
    {i : Nat} (hi : i < a.val.length) :
    Compact q (policy d plan a z i (wire (feed d plan a ω x i))) ∧
      Format (policy d plan a z i (wire (feed d plan a ω x i))).left := by
  obtain ⟨fixed,_,v,done,yes,_,last,t,b,w,cap,_,_⟩ := hit
  obtain rfl := Spec.Partial.done.inj (run.symm.trans done)
  have trace : Recorded d plan a z ω x w := ⟨hw,fixed,run,yes,last,t,b,cap⟩
  rw [policy_eq env trace,target,nextMove]
  have h : i < (calls d plan a ω x).length := by rwa [calls_length]
  rw [List.getElem?_eq_getElem h,Option.map_some,Option.getD_some]
  rcases List.mem_append.mp (List.getElem_mem h) with real | padding
  · refine calls_compact env _ _ _ ?_ _ real
    rw [show plan.profile (d.initial ω) = d.publicInput ω from (env.server.initial ω hw).1]
    exact directory_length env.cost hw
  rw [(List.mem_replicate.mp padding).2]
  exact small q

public theorem compact (env : Conditional.Environment d plan en q)
    (hw : d.law.support ω) (hit : Cell d plan (instrument actual) q a z ω)
    (run : execute (spec d.address) (d.game.sample a ω).input = .done x)
    {i : Nat} (hi : i < a.val.length) :
    Compact q (policy d plan a z i (wire (feed d plan a ω x i))) :=
  (shaped env hw hit run hi).1

end TlsAuthentication.Foundations.Signatures.Order.Online
