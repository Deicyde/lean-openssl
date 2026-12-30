module

public import TlsAuthentication.Foundations.SignRunHistory
import all TlsAuthentication.Foundations.SignSourceDispatch
import all TlsAuthentication.Foundations.SignServiceTrace
import all TlsAuthentication.Targets.Adversary
import all TlsAuthentication.Targets.Game
import all tls.Connection

/-!
# Aligning service request indices with network positions

The network program and the signing game use different transcripts.
Filtering the recovered past yields precisely the input requests of
the service rounds before this position. The current question is the
very next service row even after arbitrary non-service commands.
-/

namespace TlsAuthentication.Foundations.Signatures.Order.ServiceRun
open Targets Circuit Composition Experiment Spec.TlsConn Source

variable {Ω S : Type} {d : Deployment Ω S} {a : d.Attacker} {ω : Ω} {x : Observation}
  {p : PublicInput} {i : Nat} {f : Frame S} {r : Round} {srv : Server S}
  {plan : ServicePlan S}

private theorem split_at_network (plan : ServicePlan S) (sc : Script) (st : S)
    (log : List (Call × Result)) (rs : Program) (past : Bits)
    (runEq : Circuit.run p rs past = sc)
    (round : rs[i]? = some r)
    (position : (frames srv sc st log past)[i]? = some f)
    (server : control r f.past = 5) :
    ∃ before reply after, serviceRows srv plan sc st log =
      before ++ ((index r f.past,packet r f.past),
        question srv plan f.state (index r f.past) (packet r f.past),reply) :: after ∧
      before.map Prod.fst =
        services ((rs.take i).zip (((frames srv sc st log past).take i).map Frame.past)) := by
  induction sc generalizing st log rs past i with
  | stop => simp [frames] at position
  | client cmd next ih =>
    cases rs with
    | nil => simp at round
    | cons u us =>
      obtain ⟨tag,cont⟩ := client_run runEq
      cases log with
      | nil => simp [frames] at position
      | cons pair tail =>
        obtain ⟨call,result⟩ := pair
        rw [frames] at position
        rw [frames,serviceRows]
        split at position
        · cases i with
          | zero => cases round; cases position; change control r past = 5 at server; omega
          | succ i => simp at position
        · rename_i proceed
          rw [ite_eq_right proceed,ite_eq_right proceed]
          cases i with
          | zero => cases round; cases position; change control r past = 5 at server; omega
          | succ i =>
            obtain ⟨pre,reply,post,cut,req⟩ :=
              ih result st tail us _ (cont _) (i := i) round position
            refine ⟨pre,reply,post,cut,?_⟩
            simp only [List.take_succ_cons,List.map_cons,List.zip_cons_cons,services,
              show control u past ≠ 5 by omega,↓reduceIte]
            exact req
  | corrupt key next ih =>
    cases rs with
    | nil => simp at round
    | cons u us =>
      obtain ⟨tag,_,cont⟩ := corrupt_run runEq
      rw [frames] at position
      rw [frames,serviceRows]
      cases i with
      | zero => cases round; cases position; change control r past = 5 at server; omega
      | succ i =>
        let reply := (srv.credential st key).getD []
        obtain ⟨pre,ans,post,cut,req⟩ :=
          ih reply st log us _ (cont _) (i := i) round position
        refine ⟨pre,ans,post,cut,?_⟩
        simp only [List.take_succ_cons,List.map_cons,List.zip_cons_cons,services,
          show control u past ≠ 5 by omega,↓reduceIte]
        exact req
  | server id bs next ih =>
    cases rs with
    | nil => simp at round
    | cons u us =>
      obtain ⟨tag,rfl,rfl,cont⟩ := server_run runEq
      obtain ⟨mid,reply,entries,recv⟩ : ∃ mid reply entries,
          srv.receive st (index u past) (packet u past) = (mid,reply,entries) := ⟨_,_,_,rfl⟩
      rw [frames,recv] at position
      rw [frames,serviceRows,recv]
      cases i with
      | zero =>
        cases round
        cases position
        exact ⟨[],_,_,rfl,rfl⟩
      | succ i =>
        obtain ⟨pre,ans,post,cut,req⟩ :=
          ih reply mid log us _ (cont _) (i := i) round position
        dsimp only
        rw [cut]
        refine ⟨_ :: pre,ans,post,rfl,?_⟩
        simp only [List.take_succ_cons,List.map_cons,List.zip_cons_cons,services,tag,
          ↓reduceIte,req]

/-- The prefix, ending immediately before the current request, is
computed from one public frame. The first subsequent service row
specifies the original signing-game question. -/
public theorem request_split (plan : ServicePlan S)
    (round : a.val[i]? = some r) (position : (positions d a ω x)[i]? = some f)
    (server : control r f.past = 5) :
    ∃ before reply after, serviceRows d.server plan (d.game.script a ω) (d.initial ω) x.log =
      before ++ ((index r f.past,packet r f.past),
        question d.server plan f.state (index r f.past) (packet r f.past),reply) :: after ∧
      before.map Prod.fst =
        requestsBefore a.val i (initialBits (d.publicInput ω)) f.past := by
  rw [requestsBefore,previous_exact position]
  exact split_at_network (p := d.publicInput ω) plan (d.game.script a ω) (d.initial ω)
    x.log a.val (initialBits (d.publicInput ω)) rfl round position server

end TlsAuthentication.Foundations.Signatures.Order.ServiceRun
