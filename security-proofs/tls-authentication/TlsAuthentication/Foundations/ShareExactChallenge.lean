module

public import TlsAuthentication.Foundations.ShareExactService
public import TlsAuthentication.Foundations.SessionProductChannel
import all TlsAuthentication.Foundations.Channel
import all TlsAuthentication.Foundations.ShareCasesLaw
import all tls.KeySchedule

/-!
# The actual mixed exchange challenge

The client and server windows come from different sources. The challenge's
independent digest is taken from the head of the common schedule reserve.
Advice keeps the complement of all three windows and the host grid.
-/
namespace TlsAuthentication.Foundations.Origins.ShareExact
open Targets Composition Witness Spec.TlsConn Spec.Tlsext Spec.Tls13 Channel SessionProduct
attribute [local irreducible] Witness.bytes exchange

variable {Ω S : Type} {d : Deployment Ω S} {plan : ServicePlan S} {en : Enrollment Ω}
  {q : Resources} {n i off : Nat} {s : Suite} {g : NamedGroup}

private theorem map_aux {Ω A B : Type} {d : Law Ω} {obs : Ω → A} {tape : Ω → Bytes}
    {m : Nat} (h : Split d obs tape m) (f : A → B) :
    Split d (fun x => f (obs x)) tape m := by
  refine ⟨h.uniform,d.swap_joint _ _ ?_⟩
  intro bs a
  exact d.independent_event tape obs (d.swap_joint obs tape h.joint) bs
    (fun x => f (obs x) = a) (by intro x y _ _ eq; rw [eq])

private theorem generator (width : 32 ≤ q.draws) (fit : off + clientWidth g ≤ q.draws) :
    Split (extend (Witness.bytes 32) (q.draws - 32))
      (fun x => ((x.1 ++ x.2).take off, ((x.1 ++ x.2).drop off).drop (clientWidth g)))
      (fun x => ((x.1 ++ x.2).drop off).take (clientWidth g)) (clientWidth g) := by
  have all := ShareCases.constant (concat_uniform 32 (q.draws - 32))
  rw [Nat.add_sub_of_le width] at all
  exact map_aux (all.interval off (clientWidth g) fit) (fun z => (z.1.2,z.2))

private theorem digest (room : s.hash.L ≤ n) :
    Split (Witness.bytes n) (fun bs => bs.drop s.hash.L) (fun bs => bs.take s.hash.L)
      s.hash.L := by
  have all := ShareCases.constant (bytes_uniform n)
  have sized : Split (Witness.bytes n) (fun _ => ()) id (s.hash.L + (n - s.hash.L)) := by
    rw [Nat.add_sub_of_le room]; exact all
  exact map_aux sized.first Prod.snd

public structure Advice (d : Deployment Ω S) where
  clientBefore : Bytes
  clientAfter : Bytes
  host : Fin (d.limits.rounds + 1) → Fin d.limits.bytesPerPart → UInt8
  serviceBefore : Bytes
  serviceAfter : Bytes
  reserveAfter : Bytes

@[expose] public def advice (d : Deployment Ω S) (plan : ServicePlan S) (en : Enrollment Ω)
    (i off : Nat) (s : Suite) (g : NamedGroup) (x : Draw Ω) : Advice d :=
  let aux := serviceOutside d plan en i g (project x)
  ⟨(Generator.tape x).take off, ((Generator.tape x).drop off).drop (clientWidth g),
    aux.1.1, aux.1.2, aux.2, (reserve x).drop s.hash.L⟩

@[expose] public def input (d : Deployment Ω S) (i off : Nat) (g : NamedGroup) (x : Draw Ω) : Bytes :=
  ((Generator.tape x).drop off).take (clientWidth g) ++ serverCoins d i g (project x)

@[expose] public def mixed (d : Deployment Ω S) (i off : Nat) (s : Suite) (g : NamedGroup)
    (x : Draw Ω) : Bytes :=
  input d i off g x ++ (reserve x).take s.hash.L

public theorem mixed_split (coins : IndependentCoins d plan en)
    (width : 32 ≤ q.draws) (lt : i < plan.slots) (fit : off + clientWidth g ≤ q.draws)
    (room : s.hash.L ≤ n) :
    Split (law d.law q n) (advice d plan en i off s g) (mixed d i off s g)
      (clientWidth g + serverWidth g + s.hash.L) := by
  have pair := append (server_split coins lt g) (digest room)
  have all := prepend pair (generator width fit)
  rw [Nat.add_assoc]
  refine change_tape (map_aux all (fun z => Advice.mk (d := d)
    z.1.1 z.1.2 z.2.1.1.1 z.2.1.1.2 z.2.1.2 z.2.2)) ?_
  intro x _
  unfold mixed input
  rw [List.append_assoc]
  rfl

/-- A player selected solely from the retained complement meets the exact
independence clause of the original single-test extracted-key game. -/
@[expose] public def challenge (coins : IndependentCoins d plan en)
    (width : 32 ≤ q.draws) (lt : i < plan.slots) (fit : off + clientWidth g ≤ q.draws)
    (room : s.hash.L ≤ n) (choose : Advice d → EligiblePlayer (q.limits 0)) :
    Oracle.Challenge (law d.law q n) (q.limits 0) (clientWidth g + serverWidth g + s.hash.L) :=
  (mixed_split coins width lt fit room).challenge choose

public theorem input_length (coins : IndependentCoins d plan en)
    (width : 32 ≤ q.draws) (lt : i < plan.slots) (fit : off + clientWidth g ≤ q.draws)
    {x : Draw Ω} (hx : (law d.law q n).support x) :
    (input d i off g x).length = clientWidth g + serverWidth g :=
  (ShareCases.input_uniform (SessionProduct.product d.law q n width) coins lt g fit).1 x hx

public theorem challenge_parts (coins : IndependentCoins d plan en)
    (width : 32 ≤ q.draws) (lt : i < plan.slots) (fit : off + clientWidth g ≤ q.draws)
    (room : s.hash.L ≤ n) (choose : Advice d → EligiblePlayer (q.limits 0))
    {x : Draw Ω} (hx : (law d.law q n).support x) :
    let c := challenge coins width lt fit room choose
    let k := clientWidth g + serverWidth g
    (c.tape x).take k = input d i off g x ∧ (c.tape x).drop k = (reserve x).take s.hash.L ∧
      c.player x = choose (advice d plan en i off s g x) := by
  have len := input_length coins width lt fit hx
  exact ⟨List.take_left' len,List.drop_left' len,rfl⟩

end TlsAuthentication.Foundations.Origins.ShareExact
