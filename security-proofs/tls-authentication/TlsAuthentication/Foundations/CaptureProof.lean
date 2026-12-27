module

public import TlsAuthentication.Foundations.CaptureRun
public import TlsAuthentication.Foundations.CaptureTrace
import all TlsAuthentication.Foundations.CaptureFlight
import all Spec
import all tls.Connection
import all tls.Connection.State
import all HostComp
import all Partial

/-!
# From local connect invariants to the complete recording obligation

The remaining local proof must follow the driver through its record loop,
prove the annotation accurate at each successful step and yield the exact
keys and TLS record boundaries at completion. The generic lifting here
handles host indexing, arbitrary intermediate calls, the two queues, the
checked flight's reported key, deterministic extraction and validation time.
-/

namespace TlsAuthentication.Targets.Recorder
open Spec.TlsConn Spec.Tlsext Composition Experiment Foundations

/-- What a connected driver invariant has to say about the consumed and
generated prefixes. The successful pure run itself supplies the negotiated
session and all the protocol checks via `handshake_extracted`. There is no assumption about an observation, network,
server, issued certificate, freshness, clock policy, or implementation. -/
@[expose] public def Finishes (cfg : Config) (P : Invariant) : Prop :=
  ∀ s t consumed produced, P (core s) t consumed produced → s.stage = .connected →
    Runs (handshake cfg) t () [] ∧
    ∀ (b : Wire) (w : Flight), extractFlight t = some (b,w) →
      s.records.readKeys.map TrafficKeys.secret = some w.completed.serverApplicationSecret ∧
      s.records.writeKeys.map TrafficKeys.secret = some w.completed.clientApplicationSecret ∧
      ∃ clear protectedBytes outgoing rest,
        consumed = clear ++ protectedBytes ∧ ClearRecords clear b.inboundClear ∧
        ProtectedRecords w.before.serverHandshakeSecret 0 protectedBytes b.encryptedFlight ∧
        produced = outgoing ++ rest ∧ ClearRecords outgoing b.outboundClear

/-- The driver invariant is independent of the application's BIO queues. -/
public structure Induction (addr : Vector UInt8 4) (cfg : Config) (log : Annotation)
    (P : Invariant) : Prop where
  start : ∀ rng, P {cfg, rng} [] [] []
  keep : Advances addr log P
  finish : Finishes cfg P

variable {addr : Vector UInt8 4} {s last : State} {t : Trace} {x : Sample}
  {v : Observation} {P : Invariant} {log : Annotation}

private theorem started
    (h : (Spec.TlsConn.setup addr x.config).run.run (x.host 0) = .done s) :
    ∃ rng, s = {cfg := x.config, rng} := by
  have go : Connect.Ends (Spec.TlsConn.setup addr x.config) s := ⟨x.host 0, fun _ => 0,h⟩
  unfold Spec.TlsConn.setup at go
  obtain ⟨_,_,go⟩ := Connect.split_bind go
  obtain ⟨_,_,go⟩ := Connect.split_bind go
  exact ⟨_, (Connect.pure_end go).symm⟩

private theorem checked {b : Wire} {w : Flight}
    (h : w.CheckedAt x.config (fun xs =>
      PostHello w.before t xs ∧ b.Negotiated x.config t w.before xs)) :
    w.CheckedAt x.config (PostHello w.before t) := by
  obtain ⟨a,c,d,e,f,i,j,k,l,m,p,r⟩ := h
  exact ⟨a,c,d,e,f,i,j,k,l,m,p.1,r⟩

private theorem seen {r : Recorder} (h : Logged r addr x.host 0 s v.log last t) :
    ∀ m, Step.incoming m ∈ t →
      Event.serverMessage (parseServerMessage m.toHandshake) ∈ last.events := by
  intro m mem
  rw [h.events]
  exact List.mem_append_right _ (List.mem_filterMap.mpr ⟨_,mem,rfl⟩)

/-- Arbitrary split writes and partial reads are covered up to and including
the original first accepting connect, with any unread suffix retained. -/
public theorem Induction.capture (inv : Induction addr x.config log P)
    (run : Composition.execute (spec addr) x.input = .done v)
    {sent : List ServerSend} (success : v.world = some sent) :
    ∃ last t b w, Captured (instrument log) addr x v last t b w ∧ b.FromBIO v last w := by
  obtain ⟨st,reached,_,conn,_⟩ := spec_acceptance run success
  obtain ⟨init,setup,steps,events⟩ := reached
  obtain ⟨rng,rfl⟩ := started (x := x) setup
  have commands := Bridge.schedule_calls (p := x.schedule) (past := []) (execute_iff.mp run).1
  have live : st.stage ≠ .failed := by rw [conn]; intro bad; cases bad
  obtain ⟨trace,taken,added,logged,input,output,endState⟩ :=
    inv.keep.plays (s := {cfg := x.config,rng}) (pairs := v.log) (inv.start rng) steps commands live
  obtain ⟨path,frames⟩ := inv.finish st trace taken added endState conn
  obtain ⟨b,w,parsed,_,wire,_,_,_,body⟩ := handshake_extracted path
  obtain ⟨read,write,clear,enc,out,rest,packet,clearOk,encOk,resp,outOk⟩ :=
    frames b w parsed
  have valid := checked (x := x) body
  have key := valid.checked.reported (seen (x := x) (v := v) logged)
  have ref : ReferenceEnd addr x v st := ⟨_,setup,steps,events⟩
  refine ⟨st,trace,b,w,⟨ref,conn,⟨_,setup,logged⟩,parsed,wire,
    path,body,⟨⟨trace,path,valid⟩,key,read,write⟩⟩,clear,enc,out,rest,?_,clearOk,encOk,?_,outOk⟩
  · change v.log.flatMap fed = _ ++ _ ++ _
    change v.log.flatMap fed = taken ++ _ at input
    rw [input,packet]
  · change v.log.flatMap drained ++ st.transport.output = _
    change _ = added at output
    exact output.trans resp

/-- Lift the local proof at each allowed profile to all five fields of the
original recording goal. The chosen annotation function is fixed globally. -/
public theorem recording_of_induction {Ω S : Type} (d : Deployment Ω S) (clock : d.game.Clock)
    (ann : Annotation)
    (localProof : ∀ ω, d.law.support ω → ∃ P, Induction d.address (d.publicInput ω).cfg ann P) :
    Recording d (instrument ann) := by
  refine ⟨instrument_erases _, ?_, d.game.unique_capture _, d.game.validation_time _ clock, ?_⟩
  · intro a ω v sent hw run success
    obtain ⟨_,inv⟩ := localProof ω hw
    obtain ⟨last,t,b,w,h,_⟩ := inv.capture (x := d.game.sample a ω) run success
    exact ⟨last,t,b,w,h⟩
  · intro a ω v sent last t b w hw run success captured
    obtain ⟨_,inv⟩ := localProof ω hw
    obtain ⟨_,_,_,_,h,bio⟩ := inv.capture (x := d.game.sample a ω) run success
    obtain ⟨rfl,rfl,rfl,rfl⟩ := h.unique captured
    exact bio

end TlsAuthentication.Targets.Recorder
