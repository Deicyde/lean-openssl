module

public import TlsAuthentication.Witness.HostUse
import all TlsAuthentication.Witness.HostUse
import all tls.Random
import all Drbg
import all Init.Data.String.Defs
import all HostComp

/-!
# Totality and exact widths of the TLS generator requests

All input bytes are arbitrary. Only lengths and request counters affect
success. The CTR_DRBG working state remains symbolic throughout.
-/
namespace TlsAuthentication.Witness.Site.UniformRng
open Targets Foundations Spec.TlsConn
open Spec (HostComp HostOp Answers)

private abbrev Work := Spec.Drbg.CtrDrbg.State alg
private abbrev DR := Spec.Drbg.Drbg Work

private theorem init_ok (e : Bytes) (h : e.length = 48) :
    ∃ s : Work, Spec.Drbg.instantiate mechanism e [] personalization = some ⟨s,1⟩ := by
  have pers : ¬ mechanism.maxPersonalizationStringLength < personalization.length := by
    decide +kernel
  have width : ¬ (48 < mechanism.minEntropyInputLength ∨
      mechanism.maxEntropyInputLength < 48) := by decide +kernel
  unfold Spec.Drbg.instantiate
  dsimp only [Option.getD]
  rw [ite_eq_right pers, h, ite_eq_right width]
  change ∃ s, (Spec.Drbg.CtrDrbg.instantiate alg e [] personalization).map _ = _
  rw [Spec.Drbg.CtrDrbg.instantiate, ite_eq_left (show alg.useDf = true by rfl)]
  exact ⟨_,rfl⟩

private theorem reseed_ok (d : DR) (e : Bytes) (h : e.length = 32) :
    ∃ s : Work, Spec.Drbg.reseed mechanism d e [] = some ⟨s,1⟩ := by
  have width : ¬ (32 < mechanism.minEntropyInputLength ∨
      mechanism.maxEntropyInputLength < 32) := by decide +kernel
  unfold Spec.Drbg.reseed
  rw [ite_eq_right (show ¬ mechanism.maxAdditionalInputLength < ([] : Bytes).length by decide),
    h,ite_eq_right width]
  change ∃ s, (Spec.Drbg.CtrDrbg.reseed alg d.state e []).map _ = _
  rw [Spec.Drbg.CtrDrbg.reseed, ite_eq_left (show alg.useDf = true by rfl)]
  exact ⟨_,rfl⟩

private theorem generate_ok (d : DR) (n : Nat) (a : Bytes)
    (hc : d.reseedCounter ≤ 65536) (hn : n ≤ 65536) (ha : a.length ≤ 4) :
    ∃ (v : Vector UInt8 n) (s : Work),
      Spec.Drbg.generate mechanism d n a = some (v.toList, ⟨s, d.reseedCounter+1⟩) := by
  have req : ¬ mechanism.maxRequest < n :=
    Nat.not_lt.mpr (Nat.le_trans hn (by decide +kernel))
  have extra : ¬ mechanism.maxAdditionalInputLength < a.length :=
    Nat.not_lt.mpr (Nat.le_trans ha (by decide +kernel))
  have count : ¬ mechanism.reseedInterval < d.reseedCounter :=
    Nat.not_lt.mpr (Nat.le_trans hc (by decide +kernel))
  unfold Spec.Drbg.generate
  rw [ite_eq_right req, ite_eq_right extra, ite_eq_right count]
  change ∃ v s, ((Spec.Drbg.CtrDrbg.generate alg d.state n a).map
    (Prod.map Vector.toList id)).map _ = _
  rw [Spec.Drbg.CtrDrbg.generate]
  simp only [show alg.useDf = true by rfl, ite_true]
  split <;> exact ⟨_,_,rfl⟩

private def primary (now k : Nat) (s : Work) : Drbg :=
  ⟨⟨s,k⟩,now,2,0⟩

private def child (now k : Nat) (s : Work) : Drbg :=
  ⟨⟨s,k⟩,now,3,2⟩

private theorem pure_bind {α β : Type} {x : OptionT HostComp α} {f : α → OptionT HostComp β}
    {a : α} {b : β} (h : x.run = .pure (some a)) (next : (f a).run = .pure (some b)) :
    (x >>= f).run = .pure (some b) := by
  let k : Option α → HostComp (Option β) := fun
    | some v => (f v).run
    | none => pure none
  change x.run.bind k = _
  rw [h]
  exact next

private theorem request (addr : Vector UInt8 4) (now k : Nat) (p : Work) (g : Rng)
    (hp : g.primary = some (primary now k p))
    (hk : k < 256) (n : Nat) (hn : n ≤ 48) :
    ∃ (v : Vector UInt8 n) (q : Work),
      (primaryRequest addr now g n addr.toList).run =
      .pure (some (v.toList, {g with primary := some (primary now (k+1) q)})) := by
  have skip : due (primary now k p) primaryInterval primaryTimeInterval now = false := by
    simp [due, primary, primaryInterval, primaryTimeInterval, Nat.not_le.mpr hk]
  obtain ⟨v,q,h⟩ := generate_ok (primary now k p).drbg n addr.toList
    (show k ≤ 65536 by omega) (by omega) (by simp)
  refine ⟨v,q,?_⟩
  unfold primaryRequest
  rw [hp]
  simp only [skip, Bool.false_eq_true, ite_false]
  refine pure_bind (a := (primary now k p,addr.toList)) rfl ?_
  dsimp only
  rw [h]
  rfl

private theorem steady (addr : Vector UInt8 4) (now i k : Nat) (p s : Work)
    (g : Rng) (priv : Bool) (hp : g.primary = some (primary now i p))
    (hs : g.secondary priv = some (child now k s)) (hk : k < 65536)
    (n : Nat) (hn : n ≤ 65536) :
    ∃ (v : Vector UInt8 n) (t : Work),
      (secondaryRequest addr now g priv n).run =
      .pure (some (v.toList, g.setSecondary priv (child now (k+1) t))) := by
  have small : ¬ secondaryInterval ≤ k := Nat.not_le.mpr hk
  have skip : due (child now k s) secondaryInterval secondaryTimeInterval now = false := by
    simp [due, child, secondaryTimeInterval,small]
  obtain ⟨v,q,h⟩ := generate_ok (child now k s).drbg n []
    (Nat.le_of_lt hk) hn (by decide)
  refine ⟨v,q,?_⟩
  unfold secondaryRequest
  rw [hs]
  dsimp only
  rw [hp]
  have same : ((primary now i p).count != (child now k s).parentCount) = false := rfl
  simp only [skip, same, Bool.or_self, Bool.false_eq_true, ite_false]
  refine pure_bind (a := (child now k s,g)) rfl ?_
  dsimp only
  rw [h]
  rfl

private theorem new_child (addr : Vector UInt8 4) (now k : Nat) (p : Work)
    (g : Rng) (priv : Bool) (hp : g.primary = some (primary now k p))
    (hk : k < 256) :
    ∃ (q s : Work),
      (do
        let (e,r) ← primaryRequest addr now g 48 addr.toList
        let some d := Spec.Drbg.instantiate mechanism e [] personalization | failure
        pure (r.setSecondary priv ⟨d,now,nextCount 1,0⟩) : OptionT HostComp Rng).run =
      .pure (some (({g with primary := some (primary now (k+1) q)} : Rng).setSecondary priv
        (primary now 1 s))) := by
  obtain ⟨v,q,eq⟩ := request addr now k p g hp hk 48 (by decide)
  obtain ⟨s,inst⟩ := init_ok v.toList (by simp)
  refine ⟨q,s,pure_bind eq ?_⟩
  dsimp only
  rw [inst]
  rfl

private theorem first_child (addr : Vector UInt8 4) (now k n : Nat) (p s : Work)
    (g : Rng) (priv : Bool) (hp : g.primary = some (primary now k p))
    (hs : g.secondary priv = some (primary now 1 s)) (hk : k < 256) (hn : n ≤ 48) :
    ∃ (v : Vector UInt8 n) (q t : Work),
      (secondaryRequest addr now g priv n).run =
      .pure (some (v.toList, ({g with primary := some (primary now (k+1) q)} : Rng).setSecondary
        priv (child now 2 t))) := by
  obtain ⟨e,q,got⟩ := request addr now k p g hp hk 32 (by decide)
  obtain ⟨u,seeded⟩ := reseed_ok (primary now 1 s).drbg e.toList (by simp)
  obtain ⟨v,t,h⟩ := generate_ok (child now 1 u).drbg n [] (show 1 ≤ 65536 by decide)
    (by omega) (by decide)
  refine ⟨v,q,t,?_⟩
  unfold secondaryRequest
  rw [hs]
  dsimp only
  rw [hp]
  have different : ((primary now k p).count != (primary now 1 s).parentCount) = true := rfl
  simp only [different, Bool.or_true, ite_true]
  refine pure_bind got ?_
  dsimp only
  rw [seeded]
  dsimp only
  refine pure_bind (a := (child now 1 u, {g with primary := some (primary now (k+1) q)})) rfl ?_
  dsimp only
  rw [h]
  rfl

private abbrev Counter := HostOp → Nat

private theorem with_host {α β : Type} {x : OptionT HostComp α}
    {f : α → OptionT HostComp β} {ans : Answers} {i j : Counter}
    {a : α} {b : β} (h : x.run.runFrom ans i = (some a,j))
    (next : (f a).run = .pure (some b)) :
    (x >>= f).run.runFrom ans i = (some b,j) := by
  let k : Option α → HostComp (Option β) := fun
    | some v => (f v).run
    | none => pure none
  change (x.run.bind k).runFrom ans i = _
  rw [HostUse.run_bind, h]
  exact congrArg (fun p : HostComp (Option β) => p.runFrom ans j) next

private def counter (n : Nat) : Counter := fun op => if op = .clock then 1 else n

private theorem host_bind {α β : Type} (x : HostComp α) (f : α → HostComp β)
    (ans : Answers) (i : Counter) :
    (x >>= f).runFrom ans i = (f (x.runFrom ans i).1).runFrom ans (x.runFrom ans i).2 :=
  HostUse.run_bind x f ans i

private theorem read_random (ans : Answers) (n k : Nat) :
    ∃ bs : Bytes, bs.length = n ∧
      (HostComp.randomBytes n).runFrom ans (counter k) = (bs,counter (k+n)) := by
  induction n generalizing k with
  | zero => exact ⟨[],rfl,rfl⟩
  | succ n ih =>
    obtain ⟨bs,len,run⟩ := ih (k+1)
    let b := ans .randomByte k
    refine ⟨b::bs,by simp [len],?_⟩
    have update : (fun o : HostOp => if o = .randomByte then counter k .randomByte + 1
        else counter k o) = counter (k+1) := by
      funext op
      cases op <;> rfl
    rw [HostComp.randomBytes, host_bind]
    have pick : (HostComp.call .randomByte HostComp.pure : HostComp UInt8).runFrom ans (counter k) =
        (b,counter (k+1)) := by
      rw [HostComp.runFrom,update]
      rfl
    rw [pick]
    dsimp only
    rw [host_bind,run, show k + (n+1) = k+1+n by omega]
    rfl

private theorem seed (ans : Answers) (addr : Vector UInt8 4) :
    ∃ e : Bytes, e.length = 48 ∧
      (liftM (seedSource addr 48) : OptionT HostComp Bytes).run.runFrom ans (counter 0) =
        (some e,counter 48) := by
  obtain ⟨bs,len,run⟩ := read_random ans 48 0
  refine ⟨bs.mapIdx fun i b => b ^^^ addr.toList.getD i 0, by simp [len],?_⟩
  change ((seedSource addr 48).bind fun y => .pure (some y)).runFrom ans (counter 0) = _
  rw [HostUse.run_bind]
  unfold seedSource
  rw [host_bind,run]
  rfl

private theorem start (ans : Answers) (addr : Vector UInt8 4) (now : Nat) :
    ∃ p : Work, (instantiatePrimary addr now Rng.empty).run.runFrom ans (counter 0) =
      (some ⟨some (primary now 1 p),none,none⟩,counter 48) := by
  obtain ⟨e,len,run⟩ := seed ans addr
  obtain ⟨p,inst⟩ := init_ok e len
  refine ⟨p,?_⟩
  unfold instantiatePrimary
  simp only [Rng.empty]
  refine with_host run ?_
  rw [inst]
  rfl

private theorem ticket_init (ans : Answers) (addr : Vector UInt8 4) (now : Nat) :
    ∃ p s : Work, (instantiateSecondary addr now Rng.empty false).run.runFrom ans (counter 0) =
      (some ⟨some (primary now 2 p), some (primary now 1 s),none⟩,counter 48) := by
  obtain ⟨p,beg⟩ := start ans addr now
  obtain ⟨q,s,eq⟩ := new_child addr now 1 p ⟨some (primary now 1 p),none,none⟩ false
    rfl (by decide)
  refine ⟨q,s,?_⟩
  unfold instantiateSecondary
  simp only [Rng.empty, Rng.secondary, Bool.false_eq_true,ite_false]
  exact with_host beg eq

private theorem cookie_init (addr : Vector UInt8 4) (now : Nat) (p s : Work) :
    let g : Rng := ⟨some (primary now 3 p), some (child now 2 s), none⟩
    ∃ q t : Work, (instantiateSecondary addr now g true).run =
      .pure (some ⟨some (primary now 4 q), some (child now 2 s), some (primary now 1 t)⟩) := by
  let g : Rng := ⟨some (primary now 3 p),some (child now 2 s),none⟩
  obtain ⟨q,t,eq⟩ := new_child addr now 3 p g true rfl (by decide)
  refine ⟨q,t,?_⟩
  unfold instantiateSecondary
  simp only [Rng.secondary,ite_true]
  exact pure_bind (a := g) rfl eq

private theorem draw_one {addr : Vector UInt8 4} {now n : Nat} {g s t : Rng} {priv : Bool}
    {v : Bytes}
    (hn : 0 < n ∧ n < 2^16)
    (init : (instantiateSecondary addr now g priv).run = .pure (some s))
    (req : (secondaryRequest addr now s priv n).run = .pure (some (v,t))) :
    (Spec.TlsConn.bytes addr now g priv n).run = .pure (some (v,t)) := by
  unfold Spec.TlsConn.bytes
  refine pure_bind init ?_
  simp only [Nat.div_eq_of_lt hn.2, Nat.mod_eq_of_lt hn.2, Nat.ne_of_gt hn.1,
    ite_false, List.replicate_zero, List.nil_append, List.foldlM_cons, List.foldlM_nil]
  exact pure_bind (a := (v,t)) (pure_bind req rfl) rfl

private theorem ticket (ans : Answers) (env : Env) :
    ∃ (v : Vector UInt8 16) (p s : Work),
      (Rng.empty.draw env .publicDrbg 16).run.runFrom ans (counter 0) =
      (some (v.toList,⟨some (primary env.now 3 p), some (child env.now 2 s), none⟩),
        counter 48) := by
  obtain ⟨p,s,init⟩ := ticket_init ans env.primaryDrbgAddress env.now
  obtain ⟨v,q,t,req⟩ := first_child env.primaryDrbgAddress env.now 2 16 p s
    ⟨some (primary env.now 2 p),some (primary env.now 1 s),none⟩ false rfl rfl
    (by decide) (by decide)
  refine ⟨v,q,t,?_⟩
  change (Spec.TlsConn.bytes env.primaryDrbgAddress env.now Rng.empty false 16).run.runFrom
    ans (counter 0) = _
  unfold Spec.TlsConn.bytes
  refine with_host init ?_
  simp only [show 16 / 2 ^ 16 = 0 by decide, show 16 % 2^16 = 16 by decide,
    show (16 : Nat) ≠ 0 by decide, ite_false, List.replicate_zero, List.nil_append,
    List.foldlM_cons, List.foldlM_nil]
  refine pure_bind (a := (v.toList,⟨some (primary env.now 3 q),some (child env.now 2 t),none⟩))
    ?_ rfl
  exact pure_bind req rfl

private def live (now : Nat) (p : Work) (i : Nat) (s : Work) (k : Nat) (t : Work) : Rng :=
  ⟨some (primary now 5 p),some (child now i s),some (child now k t)⟩

private theorem cookie (env : Env) (p s : Work) :
    let g : Rng := ⟨some (primary env.now 3 p), some (child env.now 2 s), none⟩
    ∃ (v : Vector UInt8 32) (q t : Work),
      (g.draw env .privateDrbg 32).run = .pure (some (v.toList,live env.now q 2 s 2 t)) := by
  obtain ⟨q,t,init⟩ := cookie_init env.primaryDrbgAddress env.now p s
  obtain ⟨v,u,w,req⟩ := first_child env.primaryDrbgAddress env.now 4 32 q t
    ⟨some (primary env.now 4 q),some (child env.now 2 s),some (primary env.now 1 t)⟩
    true rfl rfl (by decide) (by decide)
  exact ⟨v,u,w,draw_one (by decide) init req⟩

private theorem public_draw (env : Env) (p s t : Work) (i k : Nat) (h : i < 256) :
    ∃ (v : Vector UInt8 32) (s' : Work),
      ((live env.now p i s k t).draw env .publicDrbg 32).run =
        .pure (some (v.toList, live env.now p (i+1) s' k t)) := by
  let g := live env.now p i s k t
  obtain ⟨v,s',eq⟩ := steady env.primaryDrbgAddress env.now 5 i p s g false rfl rfl (by omega)
    32 (by decide)
  exact ⟨v,s',draw_one (g := g) (by decide) rfl eq⟩

private theorem private_draw (env : Env) (p s t : Work) (i k : Nat) (h : k < 256) :
    ∃ (v : Vector UInt8 32) (t' : Work),
      ((live env.now p i s k t).draw env .privateDrbg 32).run =
        .pure (some (v.toList, live env.now p i s (k+1) t')) := by
  let g := live env.now p i s k t
  obtain ⟨v,t',eq⟩ := steady env.primaryDrbgAddress env.now 5 k p t g true rfl rfl (by omega)
    32 (by decide)
  exact ⟨v,t',draw_one (g := g) (by decide) rfl eq⟩

/-- For every host stream, the ticket draw consumes exactly 48 host bytes.
The three cookie requests and the subsequent ClientHello draws have pure
successful results, without clock or random requests to the host. -/
public theorem requests (ans : Answers) (env : Env) :
    ∃ (tk : Vector UInt8 16) (c₁ c₂ c₃ random sid a : Vector UInt8 32)
      (r s t g₀ g₁ g₂ g₃ : Rng),
      (Rng.empty.draw env .publicDrbg 16).run.runFrom ans
        (fun op => if op = .clock then 1 else 0) =
        (some (tk.toList,r), fun op => if op = .clock then 1 else 48) ∧
      (r.draw env .privateDrbg 32).run = .pure (some (c₁.toList,s)) ∧
      (s.draw env .privateDrbg 32).run = .pure (some (c₂.toList,t)) ∧
      (t.draw env .privateDrbg 32).run = .pure (some (c₃.toList,g₀)) ∧
      (g₀.draw env .publicDrbg 32).run = .pure (some (random.toList,g₁)) ∧
      (g₁.draw env .publicDrbg 32).run = .pure (some (sid.toList,g₂)) ∧
      (g₂.draw env .privateDrbg 32).run = .pure (some (a.toList,g₃)) := by
  obtain ⟨tk,p,s,init⟩ := ticket ans env
  obtain ⟨c₁,q,t,seeded⟩ := cookie env p s
  obtain ⟨c₂,u,h₂⟩ := private_draw env q s t 2 2 (by decide)
  obtain ⟨c₃,w,h₃⟩ := private_draw env q s u 2 3 (by decide)
  obtain ⟨random,s₁,rand⟩ := public_draw env q s w 2 4 (by decide)
  obtain ⟨sid,s₂,ident⟩ := public_draw env q s₁ w 3 4 (by decide)
  obtain ⟨a,_,secret⟩ := private_draw env q s₂ w 4 4 (by decide)
  exact ⟨tk,c₁,c₂,c₃,random,sid,a,_,_,_,_,_,_,_,init,seeded,h₂,h₃,rand,ident,secret⟩

end TlsAuthentication.Witness.Site.UniformRng
