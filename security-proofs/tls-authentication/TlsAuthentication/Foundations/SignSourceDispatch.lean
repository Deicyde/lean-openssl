module

public import TlsAuthentication.Foundations.SignSourceAlias

/-!
# Reading control fields at the actual network boundary

Invert Circuit.run, including the failure to dispatch tag 6 when the
directory index is out of range. The continuation retains the network
encoding of the response, which differs from the signing oracle's tape.
-/

namespace TlsAuthentication.Foundations.Signatures.Order.Source
open Targets Targets.Recorder Circuit Composition Experiment Spec.TlsConn

variable {p : PublicInput} {r : Round} {rs : Program} {past : Bits}

@[expose] public def control (r : Round) (past : Bits) := readNat (gates past r.code) r.tag.toList
@[expose] public def index (r : Round) (past : Bits) := readNat (gates past r.code) r.argument
@[expose] public def packet (r : Round) (past : Bits) := Oracle.payload (gates past r.code) r

public theorem client_run {cmd : Command} {next : Result → Script}
    (eq : run p (r :: rs) past = .client cmd next) :
    control r past < 5 ∧
      ∀ result, run p rs (past ++ clientReply result) = next result := by
  rw [run] at eq
  dsimp only at eq
  unfold control
  split at eq
  all_goals first
    | contradiction
    | cases eq; exact ⟨by omega,fun _ => rfl⟩
    | split at eq <;> contradiction

public theorem server_run {id : Nat} {bs : Bytes} {next : Bytes → Script}
    (eq : run p (r :: rs) past = .server id bs next) :
    control r past = 5 ∧ index r past = id ∧ packet r past = bs ∧
      ∀ reply, run p rs (past ++ octets reply) = next reply := by
  rw [run] at eq
  dsimp only at eq
  unfold control
  split at eq
  all_goals first
    | contradiction
    | cases eq; exact ⟨by assumption,rfl,rfl,fun _ => rfl⟩
    | split at eq <;> contradiction

public theorem corrupt_run {k : Key} {next : Bytes → Script}
    (eq : run p (r :: rs) past = .corrupt k next) :
    control r past = 6 ∧ HasKey p k (index r past) ∧
      ∀ reply, run p rs (past ++ octets reply) = next reply := by
  rw [run] at eq
  dsimp only at eq
  unfold control index
  split at eq <;> try contradiction
  split at eq <;> try contradiction
  cases eq
  exact ⟨by assumption,⟨_,by assumption,rfl⟩,fun _ => rfl⟩

public structure Frame (S : Type) where
  past : Bits
  state : S

/-- Public input plus previous network replies at each visited position,
with the actual service state retained only for the proof. -/
@[expose] public def frames {S : Type} (srv : Server S) :
    Script → S → List (Call × Result) → Bits → List (Frame S)
  | .stop, _, _, _ => []
  | .client _ _, _, [], _ => []
  | .client cmd next, s, (call,result) :: more, past =>
      if call ≠ cmd.call ∨ (call,result) = (Call.connect,Result.ret 1) then [⟨past,s⟩]
      else ⟨past,s⟩ :: frames srv (next result) s more (past ++ clientReply result)
  | .corrupt k next, s, log, past =>
      let reply := (srv.credential s k).getD []
      ⟨past,s⟩ :: frames srv (next reply) s log (past ++ octets reply)
  | .server id bs next, s, log, past =>
      let (mid,reply,_) := srv.receive s id bs
      ⟨past,s⟩ :: frames srv (next reply) mid log (past ++ octets reply)

end TlsAuthentication.Foundations.Signatures.Order.Source
