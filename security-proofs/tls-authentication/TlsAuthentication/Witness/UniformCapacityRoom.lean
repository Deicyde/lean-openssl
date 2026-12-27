module

public import TlsAuthentication.Witness.UniformCapacity
import all TlsAuthentication.Witness.UniformCapacity
import all TlsAuthentication.Witness.UniformRngCore
import all TlsAuthentication.Witness.UniformRngSetup
import all TlsAuthentication.Witness.DriverActions
import all TlsAuthentication.Witness.ClientRun
import all Drbg
import all tls.Connection
import all tls.Connection.State
import all tls.Connection.Driver
import all tls.Client
import all tls.ClientComp
import all tls.Records.Keys
import all tls.Records.Output
import all tls.Records.Input
import all tls.Alerts
import all tls.Wire
import all tls.Random
import all Spec
import all HostComp
import all Partial
import all Init.Data.Range.Basic
import Init.Data.Range.Lemmas

/-! # A uniform reserve of 65,532 post-setup requests -/
namespace TlsAuthentication.Witness.Site.Capacity
open Spec.TlsConn Spec.Tlsext Targets Foundations
open Spec (HostComp PartialComp)
open Driver (env)
open Handshake (Client)

open UniformRng
open Handshake (address)

attribute [local irreducible] law credential key secret profile Rng.setup
  Handshake.openClient Spec.TlsConn.setup gridHost

/-- The primary has already supplied both child seeds. Both child generators
can service at least `n` further requests before the next reseed. -/
public def Room (n : Nat) (g : Rng) : Prop :=
  ∃ (p : Spec.Drbg.CtrDrbg.State alg) (i : Nat) (s : Spec.Drbg.CtrDrbg.State alg)
    (k : Nat) (t : Spec.Drbg.CtrDrbg.State alg),
    i+n ≤ 65536 ∧ k+n ≤ 65536 ∧ g = live env.now p i s k t

public theorem Room.shrink {m n : Nat} {g : Rng} (h : Room n g) (le : m ≤ n) : Room m g := by
  obtain ⟨p,i,s,k,t,pi,pk,eq⟩ := h
  exact ⟨p,i,s,k,t,by omega,by omega,eq⟩

/-- All requested values are correctly sized and updating either generator
uses only its internal state. -/
public theorem Room.draw {n : Nat} {g : Rng} (h : Room (n+1) g) (src : RandomSource)
    (width : Nat) (hw : 0 < width ∧ width < 65536) :
    ∃ (v : Vector UInt8 width) (g' : Rng),
      (g.draw env src width).run = .pure (some (v.toList,g')) ∧ Room n g' := by
  obtain ⟨p,i,s,k,t,pi,pk,rfl⟩ := h
  let g := live env.now p i s k t
  cases src with
  | publicDrbg =>
    obtain ⟨v,u,req⟩ := steady env.primaryDrbgAddress env.now 5 i p s g false
      rfl rfl (by omega) width (Nat.le_of_lt hw.2)
    exact ⟨v,live env.now p (i+1) u k t,draw_one (g := g) hw rfl req,
      p,i+1,u,k,t,by omega,by omega,rfl⟩
  | privateDrbg =>
    obtain ⟨v,u,req⟩ := steady env.primaryDrbgAddress env.now 5 k p t g true
      rfl rfl (by omega) width (Nat.le_of_lt hw.2)
    exact ⟨v,live env.now p i s (k+1) u,draw_one (g := g) hw rfl req,
      p,i,s,k+1,u,by omega,by omega,rfl⟩

/-- The four original setup requests leave both generators ready. -/
public theorem initial_room {issue : Issuer} (plain : Plain issue) (ω : Tape) {g : Rng}
    (init : Handshake.openClient issue ω =
      (.done {cfg := (profile issue ω.1.1).cfg,rng := g},48)) : Room 65532 g := by
  obtain ⟨_,p,s,first⟩ := ticket (gridHost epoch ω.2 0) env
  obtain ⟨_,q,t,seeded⟩ := cookie env p s
  obtain ⟨_,u,h₂⟩ := private_draw env q s t 2 2 (by decide)
  obtain ⟨_,w,h₃⟩ := private_draw env q s u 2 3 (by decide)
  have exactSetup := SampleRun.open_setup (w := ω) (issue := issue)
    (SampleRun.setup_seq (env := env) (plain ω.1.1) (SampleRun.setup_request first)
      (SampleRun.fixed_request seeded) (SampleRun.fixed_request h₂) (SampleRun.fixed_request h₃))
  have eq := Spec.Partial.done.inj (Prod.mk.inj (init.symm.trans exactSetup)).1
  exact ⟨q,2,s,4,w,by decide,by decide,congrArg (·.rng) eq⟩

end TlsAuthentication.Witness.Site.Capacity
