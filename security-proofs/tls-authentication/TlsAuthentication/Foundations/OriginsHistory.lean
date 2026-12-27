module

public import TlsAuthentication.Foundations.OriginsEmit

/-!
# The inductive invariant of the private server log

Once a slot finishes, its identifier occurs in the log at most once.
Every slot still available has no previous Finished and has exactly
the input and output described by its buffer and retry state.
-/

namespace TlsAuthentication.Foundations.Origins
open Targets Experiment Spec.TlsConn Service

variable {S : Type} {srv : Server S} {plan : ServicePlan S} {initial s next : S}
  {h : History} {id : Nat} {packet reply : Bytes} {entries : History}

@[expose] public def ids (h : History) : List Nat :=
  h.filterMap fun e => match e with
    | .finish id _ => some id
    | _ => none

private theorem ids_append (h k : History) : ids (h ++ k) = ids h ++ ids k :=
  List.filterMap_append

public structure Safe (srv : Server S) (plan : ServicePlan S) (initial s : S)
    (h : History) : Prop where
  persistent : srv.ephemeral s = srv.ephemeral initial
  single : (ids h).Nodup
  issued : ∀ id peer, Entry.finish id peer ∈ h → Origin srv initial h id peer
  available : ∀ id, id < plan.slots → (plan.slot s id).consumed = false →
    id ∉ ids h ∧ Pending h id (plan.slot s id)

public theorem start (slots : ∀ id, plan.slot initial id = {}) :
    Safe srv plan initial initial [] := by
  refine ⟨rfl, List.nodup_nil, fun _ _ h => (List.not_mem_nil h).elim,?_⟩
  intro id _ _
  rw [slots]
  exact ⟨List.not_mem_nil, rfl, rfl⟩

/-- A client observation or credential disclosure is invisible to all slot buffers. -/
public theorem Safe.note (p : Safe srv plan initial s h) (e : Entry)
    (absent : ∀ id peer, Entry.finish id peer ≠ e) (none : ids [e] = [])
    (input : ∀ id, inputFor id [e] = []) (output : ∀ id, outputFor id [e] = []) :
    Safe srv plan initial s (h ++ [e]) := by
  refine ⟨p.persistent,?_,?_,?_⟩
  · rw [ids_append,none,List.append_nil]
    exact p.single
  · intro id peer mem
    rcases List.mem_append.mp mem with old | new
    · exact (p.issued _ _ old).append _
    · exact (absent id peer (List.mem_singleton.mp new)).elim
  · intro id lt active
    obtain ⟨fresh,pending⟩ := p.available id lt active
    rw [ids_append,none,List.append_nil]
    exact ⟨fresh,pending.keep (input _) (output _)⟩

private theorem safe_update (p : Safe srv plan initial s h)
    (persistent : srv.ephemeral next = srv.ephemeral s)
    (others : ∀ j, j ≠ id → plan.slot next j = plan.slot s j)
    (release : Release srv initial (h ++ [.input id packet]) id reply entries)
    (fresh : entries = [] ∨ id ∉ ids h)
    (active : id < plan.slots → (plan.slot next id).consumed = false →
      id ∉ ids (h ++ [.input id packet] ++ entries ++ [.output id reply]) ∧
      Pending (h ++ [.input id packet] ++ entries ++ [.output id reply]) id
        (plan.slot next id)) :
    Safe srv plan initial next (h ++ [.input id packet] ++ entries ++ [.output id reply]) := by
  refine ⟨persistent.trans p.persistent,?_,?_,?_⟩
  · cases release with
    | silent => simpa only [ids_append,show ids [.input id packet] = [] from rfl,
        show ids [.output id reply] = [] from rfl,show ids [] = [] from rfl,
        List.append_nil] using p.single
    | issued op peer origin =>
      have notUsed : id ∉ ids h := fresh.resolve_left (by simp)
      rw [ids_append,ids_append,ids_append,show ids [.input id packet] = [] from rfl,
        show ids [.output id reply] = [] from rfl,
        show ids [.sign op,.finish id peer] = [id] from rfl,List.append_nil,List.append_nil]
      exact List.nodup_append.mpr ⟨p.single,by simp,by
        intro a ha b hb
        obtain rfl := List.mem_singleton.mp hb
        rintro rfl
        exact notUsed ha⟩
  · intro j peer mem
    rw [List.append_assoc,List.append_assoc] at mem ⊢
    rcases List.mem_append.mp mem with old | new
    · exact (p.issued _ _ old).append _
    · cases release with
      | silent => simp at new
      | issued op other origin =>
        simp at new
        obtain ⟨rfl,rfl⟩ := new
        simpa [List.append_assoc] using origin
  · intro j lt enabled
    by_cases same : j = id
    · subst j
      exact active lt enabled
    rw [others j same] at enabled ⊢
    obtain ⟨unused,pending⟩ := p.available j lt enabled
    rw [List.append_assoc,List.append_assoc]
    cases release with
    | silent =>
      refine ⟨?_,pending.keep ?_ ?_⟩
      · simpa [ids,List.filterMap_append] using unused
      · simp [inputFor,Ne.symm same]
      · simp [outputFor,Ne.symm same]
    | issued op peer origin =>
      refine ⟨?_,pending.keep ?_ ?_⟩
      · simpa [ids,List.filterMap_append,same] using unused
      · simp [inputFor,Ne.symm same]
      · simp [outputFor,Ne.symm same]

/-- The state invariant is preserved by every service call, including a call
on a previously consumed slot and a request to an out-of-range identifier. -/
public theorem Safe.server (p : Safe srv plan initial s h)
    (step : plan.Step srv s id packet next reply entries) :
    Safe srv plan initial next (h ++ [.input id packet] ++ entries ++ [.output id reply]) := by
  unfold ServicePlan.Step at step
  split at step
  · rename_i enabled
    obtain ⟨fresh,pending⟩ := p.available id enabled.1 enabled.2
    have buffered := pending.push
      (show inputFor id [.input id packet] = packet by simp [inputFor]) rfl
    obtain ⟨_,_,persistent,_,others,action⟩ := step
    split at action
    · obtain ⟨rfl,rfl,slot⟩ := action
      refine safe_update p persistent others .silent (.inr fresh) ?_
      intro _ _
      rw [slot,List.append_nil]
      exact ⟨by simpa [ids,List.filterMap_append] using fresh,buffered.keep rfl (by simp [outputFor])⟩
    · obtain ⟨rfl,rfl,slot⟩ := action
      refine safe_update p persistent others .silent (.inr fresh) ?_
      intro _ active
      rw [slot] at active
      contradiction
    · obtain ⟨retry,rfl,rfl,slot⟩ := action
      refine safe_update p persistent others .silent (.inr fresh) ?_
      intro _ _
      rw [slot,List.append_nil]
      exact ⟨by simpa [ids,List.filterMap_append] using fresh,buffered.retry retry⟩
    · obtain ⟨slot,sent⟩ := action
      have release := release_send p.persistent buffered sent
      refine safe_update p persistent others release (.inr fresh) ?_
      intro _ active
      rw [slot] at active
      contradiction
  · rename_i disabled
    obtain ⟨rfl,rfl,rfl⟩ := step
    exact safe_update p rfl (fun _ _ => rfl) .silent (.inl rfl)
      (fun lt active => (disabled ⟨lt,active⟩).elim)

end TlsAuthentication.Foundations.Origins
