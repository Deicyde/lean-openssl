module

public import TlsAuthentication.Foundations.SignObsServer
public import TlsAuthentication.Foundations.SignRunDispatch
public import TlsAuthentication.Foundations.CaPathCut
import all TlsAuthentication.Foundations.CaPathCut
import all TlsAuthentication.Foundations.SignGeneralScript
import all TlsAuthentication.Foundations.SignServiceIndex
import all TlsAuthentication.Foundations.SignServiceQuery
import all TlsAuthentication.Foundations.SignServiceTrace
import all TlsAuthentication.Targets.Game
import all TlsAuthentication.Targets.Adversary
import all Spec

/-! # Simulating a network script through any requested position

The environment is rebuilt from the public parameters, ephemeral
advice, and the signing game's actual reply bits. The reference client
itself supplies each client call result. The result of the prefix is
the next signing question. No completed trace is an input.
-/

namespace TlsAuthentication.Foundations.Signatures.Order.Observed
open Targets Circuit Authority.Lookup BitsTest
open Online (Supported live needed)

open Composition Experiment Targets.Recorder Spec.TlsConn Service
variable {Ω S A : Type} {g : Game Ω S A} {plan : ServicePlan S} {s : S}
  {p : PublicInput} {tape : Bytes} {pending : History} {prior : List ServerSend}
  {xs : List (Call × Result)} {world : World}
  {d : Deployment Ω S} {a : d.Attacker} {z : Advice d} {en : Enrollment Ω}
  {q : Resources} {ω : Ω} {x : Observation}


@[expose] public def firstKey (p : PublicInput) (k : Key) :=
  (p.directory.map Grant.key).idxOf k

@[expose] public def reveal (p : PublicInput) (k : Key) : Oracle.Move :=
  let i := firstKey p k
  if i < p.directory.length then ⟨6,i,[],[]⟩ else idle

public theorem lookup_first {k : Key} (owned : ∃ g ∈ p.directory, g.key = k) :
    firstKey p k < p.directory.length ∧ Source.keyAt p (firstKey p k) = some k := by
  have hit : k ∈ p.directory.map Grant.key := List.mem_map.mpr owned
  have bound := List.idxOf_lt_length_iff.mpr hit
  have found := (List.getElem?_eq_getElem bound).trans (congrArg some (List.getElem_idxOf bound))
  rw [List.getElem?_map] at found
  rw [List.length_map] at bound
  exact ⟨bound,found⟩

public theorem reveal_correct (p : PublicInput) (k : Key) (secret : Option Bytes) :
    Source.Same p (reveal p k) (disclose p k secret).1 := by
  by_cases owned : ∃ g ∈ p.directory, g.key = k
  · obtain ⟨lt,idx⟩ := lookup_first owned
    simp only [disclose,ite_eq_left owned,reveal,ite_eq_left lt]
    exact ⟨rfl,.inr ⟨idx.trans (Source.keyAt_eq.mpr (handle_ok owned)).symm,.inl rfl⟩⟩
  have no : ¬ firstKey p k < p.directory.length := by
    intro lt
    apply owned
    apply List.mem_map.mp
    exact List.idxOf_lt_length_iff.mp (by rwa [List.length_map])
  simp only [disclose,ite_eq_right owned,reveal,ite_eq_right no]
  exact Source.Same.refl _ _

@[expose] public def prefixPlan (plan : ServicePlan S) (p : PublicInput) (tape : Bytes) :
    Script → (Nat → Slot) → Nat → Bits → Composition.Plan Call Result Oracle.Move
  | .stop, _, _, _ => .stop idle
  | .corrupt key next, slots, n, answers =>
    if n = 0 then .stop (reveal p key)
    else
      let out := decode answers
      prefixPlan plan p tape (next (out.1.getD [])) slots (n-1) out.2
  | .server id packet next, slots, n, answers =>
    let block := ServiceRun.chunk tape id
    let action := ServiceRun.advance plan p (ServiceRun.indices p) id block (slots id) packet
    if n = 0 then .stop action.2
    else
      let out := decode answers
      let sent := serviceBytes plan p id block (slots id) packet out.1
      prefixPlan plan p tape (next sent) (ServiceRun.update slots id action.1) (n-1) out.2
  | .client cmd next, slots, n, answers =>
    if n = 0 then .stop idle
    else .ask cmd.call fun r =>
      if (cmd.call,r) = (Call.connect,Result.ret 1) then .stop idle
      else prefixPlan plan p tape (next r) slots (n-1) answers.tail

end TlsAuthentication.Foundations.Signatures.Order.Observed
