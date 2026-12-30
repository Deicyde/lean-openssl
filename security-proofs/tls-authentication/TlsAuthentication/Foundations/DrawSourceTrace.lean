module

public import TlsAuthentication.Foundations.DrawSourceEntries
public import TlsAuthentication.Foundations.DrawSourceHello
public import TlsAuthentication.Foundations.DrawPath
import all TlsAuthentication.Targets.Client
import all TlsAuthentication.Handshake
import all TlsAuthentication.Foundations.FullRecording
import all TlsAuthentication.Foundations.CaptureFlight
import all tls.Messages.Authentication
import all tls.Messages.Session
import all tls.Connection.State

/-! # Generator requests on a captured first connection

The hello builders and optional retry are followed by a bounded block of
public 16-byte draws, then only private blinding draws. This decomposition
uses the original certificate and signature traces, including repetitions.
-/

namespace TlsAuthentication.Targets.Recorder.DrawSource
open Composition Experiment Spec.TlsConn Progress

variable {r : Recorder} {addr : Vector UInt8 4} {x : Sample} {v : Observation}
  {last : State} {t : Trace} {b : Wire} {w : Flight}

private theorem after_hello {cfg : Config} {s : Session} {u : Trace}
    (h : b.Negotiated cfg t s u) :
    ∃ extra, Extra extra ∧ asks t = requests cfg ++ extra ++ asks u := by
  obtain ⟨_,_,built,_⟩ := h
  obtain ⟨extra,ok,eq⟩ := hello built
  refine ⟨extra,ok,?_⟩
  cases choice : b.request <;> rw [choice] at eq <;> exact eq

/-- Exact request order for every recorder satisfying the capture relation.
The public block is bounded by the configured trust store and wire bytes. -/
public theorem captured (cap : Captured r addr x v last t b w) :
    ∃ extra n ns, Extra extra ∧ Sizes ns ∧
      4 + 6 * n ≤ 6 * x.config.anchors.length + w.certificate.body.items.length ∧
      asks t = requests x.config ++ extra ++ List.replicate n (.publicDrbg,16) ++
        privateRequests ns := by
  obtain ⟨_,_,_,_,_,_,checked,_⟩ := cap
  obtain ⟨_,_,_,_,_,cert,sig,_,_,_,⟨_,neg⟩,accepted,verify⟩ := checked
  obtain ⟨extra,valid,front⟩ := after_hello neg
  obtain ⟨leaf,sent,_,parsed,_,run⟩ := accepted
  obtain ⟨xs,one,certEq⟩ := path run
  obtain ⟨ys,two,sigEq⟩ := signature verify
  let anchors := x.config.anchors.filterMap Spec.X509.decode
  let now := Spec.Calendar.DateTime.ofSeconds w.now
  let n := (Spec.CertChain.buildPathWithDraws now anchors sent leaf).2
  refine ⟨extra,n,xs ++ ys,valid,fun k m => (List.mem_append.mp m).elim (one k) (two k),?_,?_⟩
  · have lim : n ≤ anchors.length + sent.length + 1 := public_limit now anchors sent leaf
    have len : anchors.length ≤ x.config.anchors.length := List.length_filterMap_le _ _
    have size := parsed_size parsed
    rw [List.length_cons] at size
    omega
  · change asks t = requests x.config ++ extra ++ asks cert at front
    change asks cert = List.replicate n (.publicDrbg,16) ++ privateRequests xs ++ asks sig at certEq
    change asks sig = privateRequests ys ++ [] at sigEq
    simp only [front,certEq,sigEq,List.append_nil,privateRequests,List.map_append,List.append_assoc]

/-- For actual calls the driver enforces the body cap before validation,
even if the Certificate is split over multiple records and API calls. -/
public theorem actual_requests
    (done : Composition.execute (spec addr) x.input = .done v)
    (cap : Captured (instrument actual) addr x v last t b w) :
    ∃ extra n ns, Extra extra ∧ Sizes ns ∧ n ≤ x.config.anchors.length + 2730 ∧
      asks t = requests x.config ++ extra ++ List.replicate n (.publicDrbg,16) ++
        privateRequests ns := by
  obtain ⟨extra,n,ns,h,s,price,order⟩ := captured cap
  have bytes := captured_cap (actual_advances _ _) done cap
  exact ⟨extra,n,ns,h,s,by omega,order⟩

public theorem captured_widths (cap : Captured r addr x v last t b w) : Valid (asks t) := by
  obtain ⟨extra,n,ns,h,s,_,order⟩ := captured cap
  rw [order]
  refine ((hello_valid _ h).append ?_).append ?_
  · intro q m
    obtain rfl := (List.mem_replicate.mp m).2
    decide
  · intro q m
    obtain ⟨k,mem,rfl⟩ := List.mem_map.mp m
    exact s k mem

/-- In particular every handshake draw in an accepted trace is a
single-chunk request and none can be for a single byte. -/
public theorem draw_size {source : RandomSource} {count : Nat} {answer : Bytes}
    (cap : Captured r addr x v last t b w)
    (mem : Step.action (.draw source count) answer ∈ t) :
    count ∈ widths source ∧ 16 ≤ count ∧ count ≤ 66 := by
  have sized : count ∈ widths source := captured_widths cap (source,count)
    (List.mem_map.mpr ⟨((source,count),answer),List.mem_filterMap.mpr ⟨_,mem,rfl⟩,rfl⟩)
  refine ⟨sized,?_⟩
  cases source <;> simp [widths] at sized <;> omega

end TlsAuthentication.Targets.Recorder.DrawSource
