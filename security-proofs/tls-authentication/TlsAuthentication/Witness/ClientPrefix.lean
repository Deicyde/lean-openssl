module

public import TlsAuthentication.Witness.ClientCalls
public import TlsAuthentication.Witness.PublicFrontProof
import all Spec
import all HostComp
import all Partial
import all tls.Connection
import all tls.Connection.State
import all tls.Wire
import all TlsAuthentication.Witness.Site
import all TlsAuthentication.Witness.Grid
import all TlsAuthentication.Witness.Flight

/-!
# Extending actual acceptance over all unused tape positions

If a completed execution makes exactly k random requests, changing the
answers from request k onward cannot change the result or either counter.
The proof applies to the free host computation, including a looping result.
The direct selector additionally fixes X25519, which uses only the first
64 server bytes, including the public random.
-/

namespace TlsAuthentication.Witness.Site.Handshake
open Targets Foundations Composition Experiment Spec.TlsConn Spec.Tlsext
open Spec (HostComp HostOp Partial Answers)
attribute [local irreducible] law key secret credential Spec.TlsConn.setup Spec.TlsConn.step

private theorem agree {α : Type} (x : HostComp α) (a b : Answers) (cnt : HostOp → Nat)
    (clock : ∀ i, a .clock i = b .clock i)
    (rng : ∀ j, j < (x.runFrom a cnt).2 .randomByte → a .randomByte j = b .randomByte j) :
    x.runFrom b cnt = x.runFrom a cnt ∧ cnt .randomByte ≤ (x.runFrom a cnt).2 .randomByte := by
  induction x generalizing cnt with
  | pure v => exact ⟨rfl, Nat.le_refl _⟩
  | call op next ih =>
    let cnt' := fun o => if o = op then cnt op + 1 else cnt o
    have tailProof := ih (a op (cnt op)) cnt' rng
    have head : a op (cnt op) = b op (cnt op) := by
      cases op with
      | clock => exact clock _
      | randomByte => exact rng _ tailProof.2
    rw [HostComp.runFrom, ← head]
    refine ⟨tailProof.1, Nat.le_trans ?_ tailProof.2⟩
    cases op <;> simp [cnt']

private theorem reuse {α : Type} (x : HostComp α) (bs cs : Bytes) (i n : Nat) (out : α)
    (run : counted x (gridHost epoch bs i) = (out,n))
    (prefixEq : ∀ j, j < n → bs[i*256+j]?.getD 0 = cs[i*256+j]?.getD 0) :
    counted x (gridHost epoch cs i) = (out,n) := by
  have h : (x.runFrom (gridHost epoch bs i) (fun _ => 0)).2 .randomByte = n :=
    congrArg Prod.snd run
  have same := agree x (gridHost epoch bs i) (gridHost epoch cs i) (fun _ => 0)
    (fun _ => rfl) (fun j hj => prefixEq j (h ▸ hj))
  unfold counted
  rw [same.1]
  exact run

/-- The remaining 16,592 host positions can be assigned arbitrarily. -/
public theorem host_tail {issue : Issuer} {f : Direct.Front} {priv : Bytes × Bytes}
    {bs cs : Bytes} (same : bs.take 48 = cs.take 48)
    (ok : Accepted issue f (priv,bs)) : Accepted issue f (priv,cs) := by
  obtain ⟨st,mid,next,ys,op,peer,last,init,first,len,sent,sid,size,finish,good⟩ := ok
  refine ⟨st,mid,next,ys,op,peer,last,?_,?_,len,sent,sid,size,?_,good⟩
  · exact reuse _ bs cs 0 48 _ init (by
      intro j hj
      have h := congrArg (fun t => t[j]?) same
      simpa only [List.getElem?_take, hj, ↓reduceIte, Nat.zero_mul, Nat.zero_add] using
        congrArg (fun t => t.getD 0) h)
  · exact reuse _ bs cs 1 0 _ first (by intros; omega)
  · exact reuse _ bs cs 4 0 _ finish (by intros; omega)

private theorem reply_eq (issue : Issuer) (seed a b xs : Bytes)
    (ha : a.length = 96) (hb : b.length = 96)
    (random : a.take 32 = b.take 32) (scalar : (a.drop 32).take 32 = (b.drop 32).take 32) :
    (Site.receive issue (Direct.responder Example.front) (initial (seed,a)) 0 xs).2 =
    (Site.receive issue (Direct.responder Example.front) (initial (seed,b)) 0 xs).2 := by
  simp only [Site.receive, initial, ha, hb, dite_true, Direct.responder, and_self,
    ↓reduceIte, List.nil_append]
  cases sel : Example.front.select (profile issue seed) {pending := xs} with
  | none => rfl
  | some d =>
    obtain ⟨_,_,valid⟩ := Example.selected_offer sel
    have width : Channel.serverWidth d.group = 32 := by rw [valid.shape.group]; rfl
    simp only [Direct.respond,width,scalar,random]

/-- The last 32 service bytes are outside this X25519 direct flight. The
private server state can change even though the reply and history agree. -/
public theorem server_tail {issue : Issuer} {seed a b bs : Bytes}
    (ha : a.length = 96) (hb : b.length = 96)
    (random : a.take 32 = b.take 32) (scalar : (a.drop 32).take 32 = (b.drop 32).take 32)
    (ok : Accepted issue Example.front ((seed,a),bs)) :
    Accepted issue Example.front ((seed,b),bs) := by
  obtain ⟨st,mid,next,ys,op,peer,last,init,first,len,sent,sid,size,finish,good⟩ := ok
  have same := reply_eq issue seed a b mid.transport.output ha hb random scalar
  let v := exchange issue Example.front ((seed,b),bs) mid
  have h : v.2 = (ys, [.sign op, .finish 0 peer]) :=
    same.symm.trans (congrArg Prod.snd sent)
  exact ⟨st,mid,v.1,ys,op,peer,last,init,first,len,congrArg (Prod.mk v.1) h,sid,size,finish,good⟩

end TlsAuthentication.Witness.Site.Handshake
