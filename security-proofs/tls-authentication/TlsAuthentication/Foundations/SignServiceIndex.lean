module

public import TlsAuthentication.Foundations.SignServiceRouting
public import TlsAuthentication.Foundations.SignSourceAlias
public import TlsAuthentication.Foundations.IndepSign
import all TlsAuthentication.Foundations.SignServiceQuery
import all TlsAuthentication.Foundations.SignServiceTrace
import all TlsAuthentication.Foundations.Service
import all TlsAuthentication.Targets.Game
import all TlsAuthentication.Targets.Adversary
import all tls.Wire

/-!
# Removing the public tie-break table

A directory can publish one verification key through multiple grants.
Find the first DER match deterministically. Two indices resolving to
the same key give exactly the same state and response in the signing
game, including failed signatures and depleted query budgets.
-/
namespace TlsAuthentication.Foundations.Signatures.Order.ServiceRun
open Targets Experiment Service Spec.TlsConn Spec.TlsClient Spec.Tlsext Source

variable {Ω S A : Type} {g : Game Ω S A} {d : Deployment Ω S} {plan : ServicePlan S}
  {srv : Server S} {st mid : S} {id : Nat} {packet reply : Bytes} {entries : History}
  {p : PublicInput} {draft : Draft} {slot : Slot} {ω : Ω} {en : Enrollment Ω}

@[expose] public def locate (p : PublicInput) (der : Bytes) : List Grant → Nat
  | [] => 0
  | grant :: rest =>
    if p.publicCertificates[grant.certificateIndex]? = some der then 0 else locate p der rest + 1

@[expose] public def indices (p : PublicInput) : List Nat :=
  p.publicCertificates.map (fun der => locate p der p.directory)

private theorem locate_mem {der : Bytes} {grants : List Grant}
    (present : ∃ g ∈ grants, p.publicCertificates[g.certificateIndex]? = some der) :
    ∃ g, grants[locate p der grants]? = some g ∧
      p.publicCertificates[g.certificateIndex]? = some der := by
  induction grants with
  | nil => simp at present
  | cons g gs ih =>
    rw [locate]
    split
    · rename_i ok; exact ⟨g,rfl,ok⟩
    · rename_i absent
      obtain ⟨other,mem,eq⟩ := present
      have tail : other ∈ gs := (List.mem_cons.mp mem).resolve_left (by rintro rfl; contradiction)
      obtain ⟨k,hit,found⟩ := ih ⟨other,tail,eq⟩
      exact ⟨k,hit,found⟩

private theorem locate_index (p : PublicInput) {der : Bytes} {xs : List Bytes}
    (mem : der ∈ xs) :
    indexFor xs (xs.map (fun bs => locate p bs p.directory)) der = locate p der p.directory := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    rw [List.map_cons,indexFor]
    split
    · rename_i eq; rw [eq]
    · rename_i ne; exact ih ((List.mem_cons.mp mem).resolve_left (Ne.symm ne))

private def Published (p : PublicInput) : Prop :=
  ∀ g ∈ p.directory, ∃ der cert, p.publicCertificates[g.certificateIndex]? = some der ∧
    Spec.X509.decode der = some cert ∧
    Spec.Keys.publicKey cert.tbsCertificate.subjectPublicKeyInfo = some g.key

public theorem locate_grant
    (published : ∀ g ∈ p.directory, ∃ der cert, p.publicCertificates[g.certificateIndex]? = some der ∧
      Spec.X509.decode der = some cert ∧
      Spec.Keys.publicKey cert.tbsCertificate.subjectPublicKeyInfo = some g.key)
    (registered : Enrolled p draft) :
    keyAt p (leafIndex p (indices p) draft.certificate) = keyAt p (handle p draft.key) := by
  have own : ∃ g ∈ p.directory, g.key = draft.key := by
    obtain ⟨grant,mem,key,_⟩ := registered
    exact ⟨grant,mem,key⟩
  obtain ⟨grant,mem,_,_,_,_,chain,head,tail,leaf,parsed,_,items,stored,decoded,key⟩ := registered
  rw [keyAt_eq.mpr (handle_ok own)]
  simp only [leafIndex,parsed,items,indices,locate_index p (List.mem_of_getElem? stored)]
  obtain ⟨g,lookup,derEq⟩ := locate_mem (p := p) ⟨grant,mem,stored⟩
  obtain ⟨der,cert,raw,parse,same⟩ := published g (List.mem_of_getElem? lookup)
  cases derEq.symm.trans raw
  cases decoded.symm.trans parse
  exact keyAt_eq.mpr ⟨g,lookup,(Option.some.inj (same.symm.trans key))⟩

private theorem bind_same {α : Type} {input : Option α} {f g : α → Option Oracle.Move}
    (all : ∀ x, Same p ((f x).getD idle) ((g x).getD idle)) :
    Same p ((input.bind f).getD idle) ((input.bind g).getD idle) := by
  cases input with
  | none => exact Same.refl _ _
  | some x => exact all x

private theorem read_eq (published : Published p) (registered : Enrolled p draft)
    (tape : Bytes) :
    Same p ((query plan p (indices p) slot draft tape).getD idle)
      ((query plan p (advice p) slot draft tape).getD idle) := by
  unfold query
  simp only [Option.bind_eq_bind,leaf_index registered]
  apply bind_same; intro offer
  apply bind_same; intro entry
  apply bind_same; rintro ⟨share,shared⟩
  dsimp only
  split
  · exact Same.refl _ _
  apply bind_same; intro hello
  apply bind_same; intro suite
  exact ⟨rfl,.inr ⟨locate_grant published registered,.inr rfl⟩⟩

private theorem checked_step (step : plan.Step srv st id packet mid reply entries)
    (pub : Published (plan.profile st)) {tape : Bytes}
    (fixed : id < plan.slots → tape = srv.ephemeral st id) :
    let out := advance plan (plan.profile st) (indices (plan.profile st)) id tape
      (plan.slot st id) packet
    out.1 = plan.slot mid id ∧ Same (plan.profile st) out.2 (question srv plan st id packet) := by
  have canon := step_eq step
  have eq : question srv plan st id packet =
      (advance plan (plan.profile st) (advice (plan.profile st)) id
        (srv.ephemeral st id) (plan.slot st id) packet).2 :=
    (congrArg Prod.snd canon).symm
  have slotEq : plan.slot mid id =
      (advance plan (plan.profile st) (advice (plan.profile st)) id
        (srv.ephemeral st id) (plan.slot st id) packet).1 :=
    (congrArg Prod.fst canon).symm
  dsimp only
  rw [eq,slotEq]
  unfold advance
  split
  · rename_i live
    rw [fixed live.1]
    unfold ServicePlan.Step at step
    rw [ite_eq_left live] at step
    have chosen := step.2.2.2.2.2
    dsimp only
    split at chosen
    · rename_i pick; rw [pick]; exact ⟨rfl,Same.refl _ _⟩
    · rename_i pick; rw [pick]; exact ⟨rfl,Same.refl _ _⟩
    · rename_i first hrr pick; rw [pick]; exact ⟨rfl,Same.refl _ _⟩
    · rename_i draft pick
      rw [pick]
      exact ⟨rfl,read_eq pub chosen.2.2.1 _⟩
  · exact ⟨rfl,Same.refl _ _⟩

@[expose] public def chunk (tape : Bytes) (i : Nat) : Bytes :=
  (tape.drop (i*96)).take 96

private theorem block {f : Nat → Bytes} {xs : List Nat} {j i : Nat}
    (all : ∀ k ∈ xs, (f k).length = 96) (atPos : xs[j]? = some i) :
    chunk (xs.flatMap f) j = f i := by
  induction xs generalizing j with
  | nil => simp at atPos
  | cons k ks ih =>
    have length := all k List.mem_cons_self
    cases j with
    | zero =>
      cases atPos
      rw [chunk,List.flatMap_cons,Nat.zero_mul,List.drop_zero,List.take_left' length]
    | succ j =>
      rw [chunk,List.flatMap_cons,Nat.succ_mul,Nat.add_comm,← List.drop_drop,List.drop_left' length]
      rw [List.getElem?_cons_succ] at atPos
      exact ih (fun x hx => all x (List.mem_cons_of_mem _ hx)) atPos

public theorem chunk_eq (coins : IndependentCoins d plan en) (hw : d.law.support ω)
    (hi : id < plan.slots) :
    chunk (ephemeralTape d plan ω) id = d.server.ephemeral (d.initial ω) id := by
  apply block
  · exact fun k mem => (coins.lengths ω hw k (List.mem_range.mp mem)).1
  · simp [hi]

end TlsAuthentication.Foundations.Signatures.Order.ServiceRun
