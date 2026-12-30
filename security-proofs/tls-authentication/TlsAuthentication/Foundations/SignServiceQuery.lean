module

public import TlsAuthentication.Foundations.SignGeneralScript
public import TlsAuthentication.Foundations.Traffic
import all TlsAuthentication.Foundations.Service
import all TlsAuthentication.Foundations.SignGeneralQuestion
import all TlsAuthentication.Foundations.SignGeneralStep
import all TlsAuthentication.Foundations.ReplayServerStep
import all tls.Wire
import all tls.Wire.Presentation
import all tls.Messages.Session

/-!
# The actual signature question as a function of one slot

The original handle uses classical choice when a public key is listed
more than once. Keep this tie break in fixed public advice, one bounded
integer per public certificate. At run time the input is the leaf's DER,
never a private key or a credential lookup.
-/
namespace TlsAuthentication.Foundations.Signatures.Order.ServiceRun
open Targets Experiment Service Spec.TlsConn Spec.TlsClient Spec.Tlsext

variable {S : Type} {p : PublicInput} {slot : Slot} {draft : Draft} {plan : ServicePlan S}
  {srv : Server S} {st mid : S} {id : Nat} {packet reply : Bytes} {entries : History}

@[expose] public noncomputable def tie (p : PublicInput) (der : Bytes) : Nat :=
  match Spec.X509.decode der with
  | none => 0
  | some cert =>
    match Spec.Keys.publicKey cert.tbsCertificate.subjectPublicKeyInfo with
    | none => 0
    | some k => handle p k

@[expose] public noncomputable def advice (p : PublicInput) : List Nat :=
  p.publicCertificates.map (tie p)

public theorem advice_length (p : PublicInput) :
    (advice p).length = p.publicCertificates.length := List.length_map _

public theorem advice_range {n : Nat} (member : n ∈ advice p) :
    n ≤ p.directory.length := by
  obtain ⟨der,_,rfl⟩ := List.mem_map.mp member
  unfold tie
  split
  · exact Nat.zero_le _
  split
  · exact Nat.zero_le _
  unfold handle
  split
  · rename_i yes
    obtain ⟨_,lookup,_⟩ := Classical.choose_spec yes
    exact Nat.le_of_lt (List.getElem?_eq_some_iff.mp lookup).choose
  · exact Nat.zero_le _

@[expose] public def indexFor : List Bytes → List Nat → Bytes → Nat
  | bs :: rest, n :: ns, der => if bs = der then n else indexFor rest ns der
  | _, _, _ => 0

private theorem index_mem (p : PublicInput) {der : Bytes} {xs : List Bytes} (h : der ∈ xs) :
    indexFor xs (xs.map (tie p)) der = tie p der := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    rw [List.map_cons,indexFor]
    split
    · rename_i eq; rw [eq]
    · rename_i ne; exact ih ((List.mem_cons.mp h).resolve_left (Ne.symm ne))

@[expose] public def leafIndex (p : PublicInput) (indices : List Nat) (msg : Incoming) : Nat :=
  match Codec.decodeExact (α := Certificate) msg.body.items with
  | none => 0
  | some chain =>
    match chain.certificate_list.items with
    | [] => 0
    | first :: _ => indexFor p.publicCertificates indices first.cert_data.items

public theorem leaf_index (registered : Enrolled p draft) :
    leafIndex p (advice p) draft.certificate = handle p draft.key := by
  obtain ⟨_,_,_,_,_,_,chain,head,tail,leaf,parsed,_,items,stored,decoded,key⟩ := registered
  simp only [leafIndex,parsed,items,advice,index_mem p (List.mem_of_getElem? stored)]
  simp only [tie,decoded,key]

/-- Compute the issue branch from the ephemeral tape fixed independently
of all signing blocks. The reply can succeed or fail after this move. -/
@[expose] public def query (plan : ServicePlan S) (p : PublicInput) (indices : List Nat)
    (slot : Slot) (draft : Draft) (tape : Bytes) : Option Oracle.Move := do
  let offer ← clientHelloMessage (Wire.bytes draft.offer)
  let client ← (offeredShares offer).find? (fun k => k.group == draft.group)
  let (share,_) ← Channel.serverExchange draft.group client.key_exchange.items
    ((tape.drop 32).take (Channel.serverWidth draft.group))
  if tape.take 32 = helloRetryRequestRandom.toList then none else
    let hello := plan.hello p slot draft (tape.take 32) share
    let sh ← serverHelloOf (Wire.bytes hello.toHandshake)
    let suite ← Spec.Tls13.cipherSuiteOf? sh.cipher_suite
    return ⟨tag draft.algorithm,leafIndex p indices draft.certificate,
      signingInput slot draft hello suite,[]⟩

private theorem issue_eq (live : id < plan.slots ∧ (plan.slot st id).consumed = false)
    (chosen : plan.choose (plan.profile st) id (prepared plan st id packet) = .issue draft)
    (send : plan.Send srv st id (prepared plan st id packet) draft reply entries) :
    (query plan (plan.profile st) (advice (plan.profile st)) (prepared plan st id packet)
      draft (srv.ephemeral st id)).getD idle = question srv plan st id packet := by
  obtain ⟨_,enrolled,offer,client,selected,_⟩ := send
  have key := leaf_index enrolled
  have offerEq := selected.2.1
  have clientEq := selected.2.2.2.2.2.2.1
  have need : Reads srv plan st id packet ↔
      (∃ share shared, Channel.serverExchange draft.group client.key_exchange.items
        (((srv.ephemeral st id).drop 32).take (Channel.serverWidth draft.group)) =
        some (share,shared)) ∧ (srv.ephemeral st id).take 32 ≠ helloRetryRequestRandom.toList := by
    constructor
    · rintro ⟨_,_,other,offer',client',share,shared,pick,sel,ex,valid⟩
      cases chosen.symm.trans pick
      obtain ⟨rfl,rfl⟩ := ReplayServer.selected_unique selected sel
      exact ⟨⟨share,shared,ex⟩,valid⟩
    · rintro ⟨⟨share,shared,ex⟩,valid⟩
      exact ⟨live.1,live.2,draft,offer,client,share,shared,chosen,selected,ex,valid⟩
  simp only [query,question,need,instruction,chosen,offerEq,clientEq,Option.bind_eq_bind,
    Option.bind_some,key]
  cases eq : Channel.serverExchange draft.group client.key_exchange.items
    (((srv.ephemeral st id).drop 32).take (Channel.serverWidth draft.group)) with
  | none => simp
  | some out =>
    obtain ⟨share,shared⟩ := out
    by_cases same : (srv.ephemeral st id).take 32 = helloRetryRequestRandom.toList
    · have rejected : ¬ Reads srv plan st id packet := fun read => (need.mp read).2 same
      simp [same,rejected]
    · have reads := need.mpr ⟨⟨share,shared,eq⟩,same⟩
      simp [same,reads]

/-- One transition using the pending input, saved retry messages, fixed
ephemeral tape and public directory indices. No callbacks are needed. -/
@[expose] public def advance (plan : ServicePlan S) (p : PublicInput) (indices : List Nat)
    (id : Nat) (tape : Bytes) (slot : Slot) (packet : Bytes) : Slot × Oracle.Move :=
  if id < plan.slots ∧ slot.consumed = false then
    let now := {slot with pending := slot.pending ++ packet}
    match plan.choose p id now with
    | .buffer => (now,idle)
    | .reject => ({consumed := true},idle)
    | .retry first hrr => ({retry := some (first,hrr)},idle)
    | .issue draft => ({consumed := true},(query plan p indices now draft tape).getD idle)
  else (slot,idle)

public theorem step_eq (step : plan.Step srv st id packet mid reply entries) :
    advance plan (plan.profile st) (advice (plan.profile st)) id (srv.ephemeral st id)
      (plan.slot st id) packet = (plan.slot mid id,question srv plan st id packet) := by
  unfold ServicePlan.Step at step
  unfold advance
  split at step
  · rename_i live
    rw [ite_eq_left live]
    obtain ⟨_,_,_,_,_,chosen⟩ := step
    dsimp only
    split at chosen
    · rename_i pick
      have silent : ¬ Reads srv plan st id packet := by
        rintro ⟨_,_,_,_,_,_,_,yes,_⟩
        cases pick.symm.trans yes
      simp only [chosen.2.2,pick,question,ite_eq_right silent]
    · rename_i pick
      have silent : ¬ Reads srv plan st id packet := by
        rintro ⟨_,_,_,_,_,_,_,yes,_⟩
        cases pick.symm.trans yes
      simp only [chosen.2.2,pick,question,ite_eq_right silent]
    · rename_i first hrr pick
      have silent : ¬ Reads srv plan st id packet := by
        rintro ⟨_,_,_,_,_,_,_,yes,_⟩
        cases pick.symm.trans yes
      simp only [chosen.2.2.2,pick,question,ite_eq_right silent]
    · rename_i draft pick
      rw [pick,chosen.1]
      exact congrArg (Prod.mk _) (issue_eq live pick chosen.2)
  · rename_i closed
    have silent : ¬ Reads srv plan st id packet := fun read => closed ⟨read.1,read.2.1⟩
    obtain ⟨rfl,_,_⟩ := step
    rw [ite_eq_right closed,question,ite_eq_right silent]

end TlsAuthentication.Foundations.Signatures.Order.ServiceRun
