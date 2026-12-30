module

public import TlsAuthentication.Foundations.GenExecRows
public import TlsAuthentication.Foundations.MoveTable
public import TlsAuthentication.Foundations.DrawChain
public import TlsAuthentication.Foundations.Capture
import all TlsAuthentication.Foundations.GenExecRows
import all TlsAuthentication.Foundations.MoveTable
import all TlsAuthentication.Targets.Client
import all Partial

/-!
# The finite set of positive inputs for the generator decision

A captured execution fixes the complete offer prefix including all
draw replies. A row without an offer is excluded before key selection.
Repeated occurrences of an offered bit string contribute one key.
-/

namespace TlsAuthentication.Foundations.Generator.Machine
open Targets Circuit Composition Experiment Recorder.Progress
open scoped Classical

variable {Ω S : Type} {d : Deployment Ω S} {plan : ServicePlan S} {en : Enrollment Ω}
  {q : Resources} {u : Ω} {a : d.Attacker} {P : Ω → Prop}

public theorem offered_unique {xs ys : List Reply} (h : Offered d q a u xs)
    (h' : Offered d q a u ys) : xs = ys := by
  obtain ⟨_,view,last,t,b,w,done,cap,⟨tail,left⟩,req⟩ := h
  obtain ⟨_,view',last',t',b',w',done',cap',⟨tail',right⟩,req'⟩ := h'
  obtain rfl := Spec.Partial.done.inj (done.symm.trans done')
  have same := (cap.unique cap').2.1
  have len := congrArg List.length (req.trans req'.symm)
  simp only [List.length_map] at len
  have sameTrace := congrArg (List.take xs.length) (left.trans (same.trans right.symm))
  have lx : (xs.map event).length = xs.length := List.length_map _
  have ly : (ys.map event).length = xs.length := (List.length_map _).trans len.symm
  rw [List.take_left' lx,List.take_left' ly] at sameTrace
  exact (replies_event xs).symm.trans ((congrArg replies sameTrace).trans (replies_event ys))

@[expose] public noncomputable def chosenReplies (d : Deployment Ω S) (q : Resources)
    (a : d.Attacker) (u : Ω) : List Reply :=
  if h : ∃ xs, Offered d q a u xs then h.choose else []

public theorem chosen_replies {xs : List Reply} (yes : Offered d q a u xs) :
    chosenReplies d q a u = xs := by
  have found : ∃ ys, Offered d q a u ys := ⟨xs,yes⟩
  rw [chosenReplies,dite_eq_left found]
  exact offered_unique found.choose_spec yes

@[expose] public noncomputable def keys (d : Deployment Ω S) (plan : ServicePlan S)
    (en : Enrollment Ω) (q : Resources) (a : d.Attacker) (P : Ω → Prop) : List Bits :=
  Oracle.Packed.keys d.law (fun u => Generator.sent d plan en u (chosenReplies d q a u))
    (fun u => P u ∧ ∃ xs, Offered d q a u xs)

public theorem mem_keys {bits : Bits} :
    bits ∈ keys d plan en q a P ↔ OfferedBits d plan en q a P bits := by
  rw [keys,Oracle.Packed.mem_keys]
  constructor
  · rintro ⟨u,hu,eq,hit,xs,offer⟩
    rw [chosen_replies offer] at eq
    exact ⟨u,xs,hu,hit,offer,eq.symm⟩
  rintro ⟨u,xs,hu,hit,offer,rfl⟩
  exact ⟨u,hu,by rw [chosen_replies offer],hit,xs,offer⟩

public theorem keys_nodup :
    (keys d plan en q a P).Nodup :=
  Authority.ReplayTable.rowKeys_nodup d.law
    (fun u => Generator.sent d plan en u (chosenReplies d q a u))
    (fun u _ => P u ∧ ∃ xs, Offered d q a u xs)

public theorem keys_le {cover : List Bits}
    (h : ∀ bits, OfferedBits d plan en q a P bits → bits ∈ cover) :
    (keys d plan en q a P).length ≤ cover.length :=
  keys_nodup.length_le_of_subset (fun _ mem => h _ (mem_keys.mp mem))

end TlsAuthentication.Foundations.Generator.Machine
