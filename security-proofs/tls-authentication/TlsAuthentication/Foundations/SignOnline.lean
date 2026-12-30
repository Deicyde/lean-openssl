module

public import TlsAuthentication.Foundations.SignOnlineContext
public import TlsAuthentication.Foundations.SignSynthesisRound
import all TlsAuthentication.Signature
import all TlsAuthentication.Handshake
import all tls.Messages.Validation
import all tls.KeySchedule
import all tls.Messages.Session

/-!
# Compiling adaptive signing requests on supported histories

Each projected round receives the public input followed by the replies
to the queries actually made so far. Neither the replies nor the
lengths of the packets have to be constant across supported runs. The
remaining semantic question is which output bits these rounds compute.
-/

namespace TlsAuthentication.Foundations.Signatures.Order.Online
open Targets Targets.Recorder Circuit Composition Experiment Spec.TlsConn

variable {Ω S : Type} {d : Deployment Ω S} {plan : ServicePlan S} {en : Enrollment Ω}
  {q : Resources} {a : d.Attacker} {z : Advice d}

public abbrev Supported (d : Deployment Ω S) (plan : ServicePlan S) (q : Resources)
    (a : d.Attacker) (z : Advice d) :=
  {u : Ω // d.law.support u ∧ Cell d plan (instrument actual) q a z u}

@[expose] public noncomputable def live (i : Nat) (u : Supported d plan q a z) :=
  Synthesis.tape d plan q a z i u.val

@[expose] public noncomputable def needed (i : Nat) (u : Supported d plan q a z) :=
  policy d plan a z i (wire (live i u))

public theorem live_size (env : Conditional.Environment d plan en q)
    (i : Nat) (u : Supported d plan q a z) :
    (live i u).length ≤ q.endpoint*q.endpoint := by
  obtain ⟨x,run,_⟩ := u.property.2.2.2
  rw [live,Synthesis.tape_eq i u.property.2 run]
  exact feed_length env u.property.1 u.property.2 run i

public theorem question_size (env : Conditional.Environment d plan en q)
    {i : Nat} (hi : i < a.val.length) (u : Supported d plan q a z) :
    Compact q (needed i u) := by
  obtain ⟨x,run,_⟩ := u.property.2.2.2
  rw [needed,live,Synthesis.tape_eq _ u.property.2 run]
  exact compact env u.property.1 u.property.2 run hi

public theorem terminal_size (env : Conditional.Environment d plan en q)
    (u : Supported d plan q a z) :
    (needed a.val.length u).tag < 8 ∧ (needed a.val.length u).index ≤ q.endpoint ∧
    (needed a.val.length u).left.length ≤ 146 ∧
    (needed a.val.length u).right.length ≤ 65535 := by
  obtain ⟨u,hw,hit⟩ := u
  have cell := hit
  obtain ⟨fixed,_,x,run,yes,_,last,t,b,w,cap,allow,_⟩ := hit
  have trace : Recorded d plan a z u x w := ⟨hw,fixed,run,yes,last,t,b,cap⟩
  rw [needed,live,Synthesis.tape_eq _ cell run]
  obtain ⟨tag,index,len,_,right,_⟩ := copies_verified cap (policy_final env trace allow)
  exact ⟨tag,Nat.le_trans (Nat.le_of_lt index) (directory_length env.cost hw),by omega,by omega⟩

/-- Separate gate programs are permitted. The charge covers all queries, the two
answer circuits, the addressing of live replies and the field lengths. -/
public theorem compile_program (env : Conditional.Environment d plan en q)
    (rs : Program) (depth : rs.length = a.val.length)
    (price : ∀ r ∈ rs, r.size ≤ q.endpoint)
    (bill : 64*size rs + 3*(rs.length*q.endpoint) + 208*q.endpoint ≤ 8*q.work)
    (queryLines : ∀ i (hi : i < rs.length), ∃ pins,
      Request q (lines rs[i] pins (live i : Supported d plan q a z → Bits)) (needed i))
    (answerLines : ∃ (r s : Round) (pins more : List Nat),
      r.size ≤ q.endpoint ∧ s.size ≤ q.endpoint ∧
      Request q (lines r pins (live a.val.length : Supported d plan q a z → Bits))
        (needed a.val.length) ∧
      Packet (lines s more (live a.val.length : Supported d plan q a z → Bits)) 65535
        (fun u => (needed a.val.length u).right)) :
    Compiled d plan q a z := by
  have questions (i : Nat) (hi : i < rs.length) :
      ∃ ask : Ask q, ∀ u : Supported d plan q a z,
        Oracle.eval (ask.query rs[i]) (live i u) = needed i u := by
    obtain ⟨pins,h⟩ := queryLines i hi
    exact make_query h (question_size env (a := a) (i := i) (by omega)) (live_size env i)
  let blankAsk : Ask q :=
    ⟨⟨#v[0,0,0],[],[],[],Nat.zero_le _,Nat.zero_le _,Nat.zero_le _⟩, Nat.zero_le _,[]⟩
  let qs := fun i => if hi : i < rs.length then (questions i hi).choose else blankAsk
  obtain ⟨r,s,pins,more,pr,ps,first,second⟩ := answerLines
  obtain ⟨left,right,final⟩ := make_answer (l := ⟨q.endpoint,d.limits.rounds,0⟩) first second (terminal_size env)
    (live_size env _) pr ps
  let f : Schedule ⟨q.endpoint,d.limits.rounds,0⟩ q := ⟨qs,left,right⟩
  have elig := f.eligible_program env.cost rs (Nat.le_refl _)
    (Nat.le_trans (Nat.le_of_eq depth) a.property.1) price bill
  refine ⟨f.program rs,elig.2,(query_length f.ask 0 _).trans depth,?_⟩
  intro u hw hit x run i c found
  let row : Supported d plan q a z := ⟨u,hw,hit⟩
  have same : live i row = feed d plan a u x i := Synthesis.tape_eq i hit run
  rw [← same]
  change Oracle.eval c (live i row) = needed i row
  have len : (f.program rs).queries.length = a.val.length := (query_length f.ask 0 _).trans depth
  by_cases hi : i < rs.length
  · rw [List.getElem?_append_left (by omega),List.getElem?_eq_getElem (by omega)] at found
    obtain rfl := Option.some.inj found
    change Oracle.eval ((queries qs 0 rs)[i]'(by rw [query_length]; exact hi)) (live i row) = _
    simp only [queries,List.getElem_map,List.getElem_zipIdx,Nat.zero_add]
    rw [show qs i = (questions i hi).choose by simp only [qs,dite_eq_left hi]]
    exact (questions i hi).choose_spec row
  · have lt := (List.getElem?_eq_some_iff.mp found).choose
    rw [List.length_append,List.length_singleton] at lt
    have eq : i = a.val.length := by omega
    rw [List.getElem?_append_right (by omega),len,eq,Nat.sub_self] at found
    obtain rfl := Option.some.inj found
    subst i
    exact final row

/-- The network program itself is always affordable, regardless of
the number of supported histories or distinct intermediate questions. -/
public theorem compile (env : Conditional.Environment d plan en q)
    (queryLines : ∀ i (hi : i < a.val.length), ∃ pins,
      Request q (lines a.val[i] pins (live i : Supported d plan q a z → Bits)) (needed i))
    (answerLines : ∃ (r s : Round) (pins more : List Nat),
      r.size ≤ d.limits.work ∧ s.size ≤ d.limits.work ∧
      Request q (lines r pins (live a.val.length : Supported d plan q a z → Bits))
        (needed a.val.length) ∧
      Packet (lines s more (live a.val.length : Supported d plan q a z → Bits)) 65535
        (fun u => (needed a.val.length u).right)) :
    Compiled d plan q a z := by
  obtain ⟨r,s,pins,more,pr,ps,first,second⟩ := answerLines
  have room : d.limits.work ≤ q.endpoint := by have := env.cost.size.network; omega
  obtain ⟨price,bill⟩ := price_of_network env.cost a
  exact compile_program env a.val rfl price bill queryLines
    ⟨r,s,pins,more,Nat.le_trans pr room,Nat.le_trans ps room,first,second⟩

/-- The same message layout covers client steps, disclosures, server steps
including failed signing calls, padding, and the final accepting forgery. -/
public theorem format_needed (env : Conditional.Environment d plan en q)
    {i : Nat} (hi : i ≤ a.val.length) (u : Supported d plan q a z) :
    Format (needed i u).left := by
  rcases Nat.lt_or_eq_of_le hi with before | rfl
  · obtain ⟨x,run,_⟩ := u.property.2.2.2
    rw [needed,live,Synthesis.tape_eq _ u.property.2 run]
    exact (shaped env u.property.1 u.property.2 run before).2
  obtain ⟨u,hw,hit⟩ := u
  have cell := hit
  obtain ⟨fixed,_,x,run,yes,_,last,t,b,w,cap,allow,_⟩ := hit
  have trace : Recorded d plan a z u x w := ⟨hw,fixed,run,yes,last,t,b,cap⟩
  rw [needed,live,Synthesis.tape_eq _ cell run,(policy_final env trace allow).2.1]
  exact format_signed (Origins.captured_digest cap) w.certified.transcript

/-- There are at most 48 nonconstant message bytes, even for an
intermediate request for which the server never returns a signature. -/
public theorem compile_digest (env : Conditional.Environment d plan en q)
    (rs : Program) (depth : rs.length = a.val.length)
    (price : ∀ r ∈ rs, r.size ≤ q.endpoint)
    (bill : 64*size rs + 3*(rs.length*q.endpoint) + 208*q.endpoint ≤ 8*q.work)
    (queryLines : ∀ i (hi : i < rs.length), ∃ pins,
      DigestRequest q (lines rs[i] pins (live i : Supported d plan q a z → Bits)) (needed i))
    (answerLines : ∃ (r s : Round) (pins more : List Nat),
      r.size ≤ q.endpoint ∧ s.size ≤ q.endpoint ∧
      DigestRequest q (lines r pins (live a.val.length : Supported d plan q a z → Bits))
        (needed a.val.length) ∧
      Packet (lines s more (live a.val.length : Supported d plan q a z → Bits)) 65535
        (fun u => (needed a.val.length u).right)) :
    Compiled d plan q a z := by
  obtain ⟨r,s,pins,more,pr,ps,first,second⟩ := answerLines
  refine compile_program env rs depth price bill ?_
    ⟨r,s,pins,more,pr,ps,first.expand (format_needed env (Nat.le_refl _)),second⟩
  intro i hi
  obtain ⟨layout,req⟩ := queryLines i hi
  exact ⟨layout,req.expand (format_needed env (by omega))⟩

end TlsAuthentication.Foundations.Signatures.Order.Online
