module

public import TlsAuthentication.Foundations.TrackReady
import all TlsAuthentication.FlightPath
import all TlsAuthentication.Resume
import all TlsAuthentication.Handshake
import all tls.Connection.State
import all tls.ClientComp
import all tls.Client
import all tls.Connection.Driver
import all HostComp

/-! # Exact bytes, keys and action trace of a successful client continuation -/

namespace TlsAuthentication.Targets.Recorder
open Spec.TlsConn Spec.Tlsext

variable {env : Env} {ans : Spec.Answers} {n m : Count} {s t : State} {u : Unit}
  {cfg : Config} {xs : Trace} {raw out : Bytes} {p : ClientComp Unit}

private theorem acted {op : ClientAction} {r : op.Result}
    (prev : Receipt (rx xs) s.records.readKeys s.received.handshakeBytes raw)
    (h : Bridge.Ok (Bridge.action op) env s r t) :
    Receipt (rx (xs ++ [.action op r])) t.records.readKeys t.received.handshakeBytes raw := by
  obtain ⟨_, _, same, keys⟩ := action_effect h
  rw [same, rx_append]
  cases op with
  | setReadKeys k =>
    change t.records.readKeys = some {secret := k} at keys
    rw [keys]
    exact .install prev
  | updateReadKeys => exact .update prev
  | _ => change t.records.readKeys = s.records.readKeys at keys; rw [keys]; exact prev

private theorem segment_io (seg : Bridge.Segment env p s xs t) :
    t.transport.input = s.transport.input ∧ incomingEvents xs = [] ∧
    ∃ added, t.transport.output = s.transport.output ++ added ∧
      ∀ past a b, Receipt (rx past) s.records.readKeys s.received.handshakeBytes a →
        Written past b s.records.writeKeys s.records.sentChangeCipherSpec →
        Receipt (rx (past ++ xs)) t.records.readKeys t.received.handshakeBytes a ∧
        Written (past ++ xs) (b ++ added) t.records.writeKeys t.records.sentChangeCipherSpec := by
  induction seg with
  | done | wait =>
    refine ⟨rfl, rfl, [], (List.append_nil _).symm, ?_⟩
    intro past a b left right
    rw [List.append_nil, List.append_nil]
    exact ⟨left,right⟩
  | @act op next a b c rest reply act _ ih =>
    obtain ⟨inp, ⟨sent, out⟩, _, _⟩ := action_effect act
    obtain ⟨inp', events, more, out', advance⟩ := ih
    refine ⟨inp'.trans inp, ?_, sent ++ more, by rw [out', out, List.append_assoc], ?_⟩
    · exact events
    · intro earlier raw written left right
      have both := advance _ _ _ (acted left act) (right.action act out)
      simpa only [List.append_assoc, List.singleton_append] using both

private theorem segment_phase (seg : Bridge.Segment env p s xs t)
    {past : Trace} (pre : ReadyFor p cfg s past raw out)
    (input : Receipt (rx (past ++ xs)) t.records.readKeys t.received.handshakeBytes raw) :
    Phase cfg t (past ++ xs) raw := by
  unfold Phase
  rcases Bridge.Segment.destination seg with ⟨r, stage, tail⟩ | ⟨stage, done⟩
  · rw [stage]
    exact ⟨Bridge.join_path pre.path tail, input.waiting⟩
  · rw [stage]
    have run := Bridge.finish_path pre.path done
    obtain ⟨b, w, extracted, _, _, _, _, _, checked⟩ := handshake_extracted run
    obtain ⟨a,c,d,e,f,g,i,j,k,h,⟨post,_⟩,rest⟩ := checked
    have exactCheck : w.Checked cfg (past ++ xs) :=
      ⟨a,c,d,e,f,g,i,j,k,h,post.suffix,rest⟩
    obtain ⟨empty, suffix⟩ := Bridge.final_actions seg pre.cut exactCheck
    refine ⟨run, by rw [seg.frame.2.2, empty], input, ?_⟩
    intro b' w' other
    rw [extracted] at other
    cases other
    exact seg.installs suffix

public theorem resumed (h : At ans n (resume p) env s u t m) :
    Effect (ReadyFor p) Tracked env ans n s m t := by
  obtain ⟨chunk, seg, clock, random⟩ := resume_at h
  obtain ⟨input, noMessages, added, output, follow⟩ := segment_io seg
  obtain ⟨config, events, received⟩ := seg.frame
  refine ⟨chunk, [], added, by rw [noMessages, List.append_nil, events], clock, random,
    input.symm, output, ?_⟩
  intro cfg past raw out ready
  rw [List.append_nil]
  obtain ⟨left, right⟩ := follow past raw out ready.read ready.written
  exact ⟨config.trans ready.config, by rw [received, ready.outside], right,
    segment_phase seg ready left⟩

end TlsAuthentication.Targets.Recorder
