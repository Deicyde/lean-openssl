module

public import TlsAuthentication.Foundations.SignRunRead
import all TlsAuthentication.Foundations.SignSourceDispatch
import all TlsAuthentication.Targets.Adversary
import all TlsAuthentication.Targets.Game
import all tls.Connection

/-!
# Recovering every prior round from the current public frame

The input consists of a prefix of the fixed network program, the initial
public bits and the reply bits in the current frame. Recompute each
control against the earlier tape at which that control was evaluated.
-/

namespace TlsAuthentication.Foundations.Signatures.Order.ServiceRun
open Targets Circuit Composition Experiment Spec.TlsConn Source

variable {Ω S : Type} {d : Deployment Ω S} {a : d.Attacker} {ω : Ω} {x : Observation}
  {p : PublicInput} {i : Nat} {f : Frame S} {r : Round} {srv : Server S}

/-- Pair each previous network round with its own input registers. -/
@[expose] public def recover : Program → Bits → Bits → List (Round × Bits)
  | [],_,_ => []
  | r :: rs,past,remaining =>
    let next := advanceTape r past remaining
    (r,past) :: recover rs next.1 next.2

@[expose] public def previous (program : Program) (i : Nat) (initial current : Bits) :
    List (Round × Bits) :=
  recover (program.take i) initial (current.drop initial.length)

private theorem recover_frames (sc : Script) (st : S) (log : List (Call × Result))
    (rs : Program) (past : Bits) (runEq : Circuit.run p rs past = sc)
    (position : (frames srv sc st log past)[i]? = some f) :
    ∃ replies, f.past = past ++ replies ∧ recover (rs.take i) past replies =
      (rs.take i).zip (((frames srv sc st log past).take i).map Frame.past) := by
  induction sc generalizing st log rs past i with
  | stop => simp [frames] at position
  | client cmd next ih =>
    cases rs with
    | nil => rw [Circuit.run] at runEq; contradiction
    | cons r rs =>
      obtain ⟨tag,cont⟩ := client_run runEq
      cases log with
      | nil => simp [frames] at position
      | cons pair tail =>
        obtain ⟨call,result⟩ := pair
        rw [frames] at position ⊢
        split at position
        · cases i with
          | zero => cases position; exact ⟨[],(List.append_nil _).symm,rfl⟩
          | succ i => simp at position
        · rename_i proceed
          rw [ite_eq_right proceed]
          cases i with
          | zero => cases position; exact ⟨[],(List.append_nil _).symm,rfl⟩
          | succ i =>
            obtain ⟨rest,eq,history⟩ := ih result st tail rs _ (cont _) (i := i) position
            refine ⟨clientReply result ++ rest,eq.trans (List.append_assoc ..),?_⟩
            rw [List.take_succ_cons,recover,advance_client tag]
            exact congrArg (List.cons _) history
  | corrupt k next ih =>
    cases rs with
    | nil => rw [Circuit.run] at runEq; contradiction
    | cons r rs =>
      obtain ⟨tag,_,cont⟩ := corrupt_run runEq
      rw [frames] at position ⊢
      cases i with
      | zero => cases position; exact ⟨[],(List.append_nil _).symm,rfl⟩
      | succ i =>
        let reply := (srv.credential st k).getD []
        obtain ⟨rest,eq,history⟩ := ih reply st log rs _ (cont _) (i := i) position
        refine ⟨octets reply ++ rest,eq.trans (List.append_assoc ..),?_⟩
        rw [List.take_succ_cons,recover,advance_bytes (by omega : 5 ≤ control r past)]
        exact congrArg (List.cons _) history
  | server id bs next ih =>
    cases rs with
    | nil => rw [Circuit.run] at runEq; contradiction
    | cons r rs =>
      obtain ⟨tag,_,_,cont⟩ := server_run runEq
      obtain ⟨mid,reply,entries,recv⟩ : ∃ mid reply entries, srv.receive st id bs =
        (mid,reply,entries) := ⟨_,_,_,rfl⟩
      rw [frames,recv] at position ⊢
      cases i with
      | zero => cases position; exact ⟨[],(List.append_nil _).symm,rfl⟩
      | succ i =>
        obtain ⟨rest,eq,history⟩ := ih reply mid log rs _ (cont _) (i := i) position
        refine ⟨octets reply ++ rest,eq.trans (List.append_assoc ..),?_⟩
        rw [List.take_succ_cons,recover,advance_bytes (by omega : 5 ≤ control r past)]
        exact congrArg (List.cons _) history

/-- Applies to every reached frame, including client, server and
disclosure operations. No assumption on the preceding commands. -/
public theorem previous_exact (position : (positions d a ω x)[i]? = some f) :
    previous a.val i (initialBits (d.publicInput ω)) f.past =
      (a.val.take i).zip (((positions d a ω x).take i).map Frame.past) := by
  obtain ⟨rest,eq,history⟩ := recover_frames (srv := d.server) (p := d.publicInput ω)
    (d.game.script a ω) (d.initial ω) x.log a.val (initialBits (d.publicInput ω)) rfl position
  rw [previous,eq,List.drop_left]
  exact history

/-- Extract only service requests, retaining the network order. -/
@[expose] public def services : List (Round × Bits) → List Request
  | [] => []
  | (r,past) :: tail =>
    if control r past = 5 then (index r past,packet r past) :: services tail
    else services tail

@[expose] public def requestsBefore (program : Program) (i : Nat) (initial current : Bits) :
    List Request :=
  services (previous program i initial current)

end TlsAuthentication.Foundations.Signatures.Order.ServiceRun
