module

public import TlsAuthentication.Witness.ClientSteps
public import TlsAuthentication.Witness.DriverExecution
public import TlsAuthentication.Witness.DriverKeys
public import TlsAuthentication.Witness.DriverRng
public import TlsAuthentication.Witness.DriverExchange
import all Spec
import all tls.Connection

/-!
# Concrete TLS client acceptance by kernel-checked driver execution

This optional module checks the two fixed inputs, including the expensive
Ed25519 and CTR_DRBG calculations. The driver proofs are independent of
these fixtures. The test keys are public. No security game is assumed.
-/
namespace TlsAuthentication.Witness.Site.SampleRun
open Targets Foundations Composition Handshake Spec.TlsConn
attribute [local irreducible] law key secret credential Spec.TlsConn.setup Spec.TlsConn.step

/-- The original connection state is reached from setup for both issuer
choices. There is no assumption about either connect, the server output,
the protocol trace or any computational security game. -/
public theorem executed (c : Bool) : Accepted ca Example.front (sample c) := by
  have hw : law.support (sample c) := supported c List.length_replicate List.length_replicate
  exact Driver.executes derive (sample c) hw (ordinary c _ _)
    (rand32 c) (sid32 c) (priv32 c) (serverScalar c)
    (rng0 c) (rng1 c) (rng2 c) (rng3 c) (setup_draws derive_apart c)
    (draw_rand c) (draw_sid c) (draw_priv c) (server_bytes c) (exchange_nonzero c)

/-- Recover the very same Boolean certificate from the symbolic execution. -/
public theorem computed : certificate = true := by
  simp only [certificate, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨⟨backupKeysDiffer,ordinaryKeysDiffer⟩,check_of_accepted (executed false)⟩,
    check_of_accepted (executed true)⟩

/-- Supported inputs, the same real client, and a delivered connection.
No client-step or game hypothesis is required for these families. -/
public theorem accepts (c : Bool) (spare tail : Bytes)
    (hs : spare.length = 32) (ht : tail.length = 16592) :
    let ω := tape c spare tail
    law.support ω ∧ ¬ Reserved ω ∧ Accepted ca Example.front ω ∧
      Raw (deployment ca peer) (program derive Example.front) ω :=
  accepted_family computed c spare tail hs ht

/-- Exact client result on the four calls, including the actual BIOs.
The final checks include the five events and both traffic-secret byte strings. -/
public theorem connected (c : Bool) (spare tail : Bytes)
    (hs : spare.length = 32) (ht : tail.length = 16592) :
    let ω := tape c spare tail
    ∃ xs ys last op serverPeer next,
      xs.length = 191 ∧ ys.length = 616 ∧
      (server ca peer).receive (initial ω.1) 0 xs =
        (next, ys, [.sign op, .finish 0 serverPeer]) ∧ op.sid = 0 ∧
      (spec address).run (profile ca ω.1.1).cfg (gridHost epoch ω.2)
        [.connect, .bioRead 65535, .bioWrite ys, .connect] =
          .done ([.ret (-1), .retBytes xs.length xs, .ret ys.length, .ret 1], last.events) ∧
      last.stage = .connected ∧ Checked (chain ca ω.1.1).leaf serverPeer last := by
  obtain ⟨xs,ys,last,op,p,next,a,b,d,e,f,g⟩ :=
    four_calls (accepts c spare tail hs ht).2.2.1
  exact ⟨xs,ys,last,op,p,next,a,b,d,e,f,g.1,g⟩

/-- All three original client obligations, specialized to any one of the
supported tapes in these families. In particular the second call succeeds
from every intermediate state actually reachable by the first call. -/
public theorem client_steps (c : Bool) (spare tail : Bytes)
    (hs : spare.length = 32) (ht : tail.length = 16592) :
    let ω := tape c spare tail
    (∀ st : Client, (setup address (profile ca ω.1.1).cfg).run.run (gridHost epoch ω.2 0) =
      .done st → ∃ mid : Client, stepAt (spec address) (gridHost epoch ω.2) 0 st .connect =
        .done (mid,.ret (-1)) ∧ mid.transport.output.length = 191) ∧
    (∀ mid, Started ca ω mid → Direct.Active ca Example.front ω mid) ∧
    (∀ mid, Started ca ω mid →
      let ys := response ca peer ω mid
      ys.length = 616 ∧ ∃ last, stepAt (spec address) (gridHost epoch ω.2) 3
        (Bio.appendInput (Bio.emptyOutput mid) ys) .connect = .done (last,.ret 1) ∧
        last.stage = .connected) := by
  obtain ⟨hw,_,ok,_⟩ := accepts c spare tail hs ht
  exact ⟨first_of_accepted ok,active_of_accepted hw ok,second ok⟩

/-- A nonvacuity result on the unchanged finite law. -/
public theorem positive_probability :
    0 < law.probability (Raw (deployment ca peer) (program derive Example.front)) :=
  positive computed

end TlsAuthentication.Witness.Site.SampleRun
