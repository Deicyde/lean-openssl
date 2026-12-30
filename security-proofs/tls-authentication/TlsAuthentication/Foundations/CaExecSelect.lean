module

public import TlsAuthentication.Foundations.CaExecBits
public import TlsAuthentication.Foundations.CaPath
import all TlsAuthentication.Foundations.CaPathSelect
import all TlsAuthentication.Foundations.CaPathCut
import all TlsAuthentication.Foundations.PKI
import all TlsAuthentication.Foundations.Randomness
import all TlsAuthentication.Targets.Game

/-! # Select one qualifying certificate without guessing an offset

Only the trust anchors, registered intermediates and validation epoch
enter path selection. The private policy and issuance status are used
in the proof. Neither appears in the selector.
-/

namespace TlsAuthentication.Foundations.Authority.Machine
open Targets Composition Experiment Circuit Spec.TlsConn Signatures.Order
open Targets.Recorder (actual instrument)
variable {Ω S A : Type} {d : Deployment Ω S} {plan : ServicePlan S} {en : Enrollment Ω}
  {g : Game Ω S A} {p : PublicInput} {s : S} {tape : Bytes} {width : Nat}
  {q : Resources} {ω : Ω} {a : d.Attacker} {z : Advice d} {x : Observation}

open ServiceRun

@[expose] public def pathInput (bits : Bits) : Option (Nat × List Bytes × List Bytes) := do
  let (p,rest) ← readPublicWithTail bits
  let (roots,rest) ← readVector readOctets rest
  let (intermediates,_) ← readVector readOctets rest
  return (p.epoch,roots,intermediates)

public theorem path_input (env : Conditional.Environment d plan en q)
    (hw : d.law.support ω) :
    pathInput (authorityInput d.game en.book ω) =
      some ((d.publicInput ω).epoch,(en.book ω).roots,(en.book ω).intermediates) := by
  unfold authorityInput
  dsimp only
  rw [List.append_assoc,pathInput,read_public_tail (env.registry.handles ω hw).1]
  simp only [publicBits,List.append_assoc,read_arrays,Bind.bind,Option.bind,Pure.pure]
  rfl

private theorem select_eq (ca : Authority) (epoch : Nat) (body : Bytes) :
    Cut.select ⟨ca.roots,ca.intermediates,[]⟩ epoch body = Cut.select ca epoch body := by
  have first (chain : List Spec.X509.Certificate) :
      Cut.first ⟨ca.roots,ca.intermediates,[]⟩ chain = Cut.first ca chain := by
    induction chain with
    | nil => rfl
    | cons c tail ih =>
      cases tail with
      | nil => rfl
      | cons parent rest =>
        rw [Cut.first,Cut.first,ih]
        rfl
  unfold Cut.select
  dsimp only
  split
  · rfl
  split
  · rfl
  rw [first]

@[expose] public def extract (bits : Bits) (body : Option Bytes) : Bytes :=
  match pathInput bits,body with
  | some (epoch,roots,intermediates),some packet =>
    Cut.select ⟨roots,intermediates,[]⟩ epoch packet
  | _,_ => []

@[expose] public def selected (addr : Vector UInt8 4) (l : Limits) (plan : ServicePlan S)
    (sign : Signer) (program : Program) (width : Nat) (tape : Bytes) (grid : Observed.Grid l)
    (bits : Bits) : Bytes :=
  extract bits (certificate addr l plan sign program width tape grid bits)

public theorem selected_eq (env : Conditional.Environment d plan en q)
    {body : Bytes} (hw : d.law.support ω) (delivery : Delivered d plan q a z ω body) :
    selected d.address d.limits plan d.server.sign a.val en.signWidth z.1 z.2
      (authorityInput d.game en.book ω) = Cut.select (en.book ω) (d.publicInput ω).epoch body := by
  obtain ⟨fixed,_,view,done,yes,last,t,b,w,cap,rfl⟩ := delivery
  unfold selected
  rw [certificate_eq env hw fixed done yes cap,extract.eq_def,path_input env hw]
  exact select_eq _ _ _

@[expose] public def pick (d : Deployment Ω S) (plan : ServicePlan S) (en : Enrollment Ω)
    (a : d.Attacker) (z : Advice d) (ω : Ω) :=
  selected d.address d.limits plan d.server.sign a.val en.signWidth z.1 z.2
    (authorityInput d.game en.book ω)

public theorem selected_edge (env : Conditional.Environment d plan en q)
    {body : Bytes} {key : Key} (hw : d.law.support ω)
    (src : Cut.Source d plan q a z ω body key) :
    (pick d plan en a z ω).length ≤ 16381 ∧
    Cut.NewEdge (en.book ω) body key (pick d plan en a z ω) := by
  rw [pick,selected_eq env hw src.delivered]
  obtain ⟨len,edge⟩ := src.new_edge env hw
  refine ⟨?_,edge⟩
  obtain ⟨i,_,eq⟩ := edge.1.2
  rw [← eq]
  exact Nat.le_trans (candidate_fits len) (by omega)

end TlsAuthentication.Foundations.Authority.Machine
