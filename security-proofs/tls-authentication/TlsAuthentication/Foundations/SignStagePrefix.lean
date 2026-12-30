module

public import TlsAuthentication.Foundations.SignStageHistory
public import TlsAuthentication.Foundations.SignStageNetwork
public import TlsAuthentication.Foundations.CaBinMin
import all TlsAuthentication.Foundations.SignSourcePrefix
import all TlsAuthentication.Foundations.SignSynthesisRound
import all TlsAuthentication.Foundations.Enrollment
import all TlsAuthentication.Foundations.Randomness
import all TlsAuthentication.Foundations.PKI
import all TlsAuthentication.Targets.Game
import all TlsAuthentication.Targets.Adversary
import all tls.Config
import all tls.Wire

/-!
# Public input wires at every reached network position

The observed signing tape and the actual network history begin with
the same public encoding. A uniform minimum follows from the supported
configuration, the published target grant, and two decoded certificates.
The trust anchor and public certificate are counted in their respective
vectors even when their encodings have the same length.
-/

namespace TlsAuthentication.Foundations.Signatures.Order.Observed
open Targets Circuit Composition Experiment Spec.TlsConn Spec.Tlsext
open Online (Supported live)

variable {Ω S : Type} {d : Deployment Ω S} {plan : ServicePlan S} {en : Enrollment Ω}
  {q : Resources} {a : d.Attacker} {z : Advice d} {r : Round}

public theorem public_pin (_env : Conditional.Environment d plan en q) (i : Nat)
    (u : Supported d plan q a z) {bs : Bits} (here : presentAt i u = some bs)
    {j : Nat} (lt : j < (initialBits (d.publicInput u.val)).length) :
    wire (live i u) j = wire bs j := by
  obtain ⟨x,done,_⟩ := u.property.2.2.2
  rw [presentAt_eq i u done] at here
  obtain ⟨frame,pos,rfl⟩ := Option.map_eq_some_iff.mp here
  obtain ⟨_,ext⟩ := Source.extension d.server (d.game.script a u.val) (d.initial u.val)
    x.log (initialBits (d.publicInput u.val)) (List.mem_of_getElem? pos)
  rw [live,Synthesis.tape_eq i u.property.2 done,feed,ext,wire,wire,
    List.getElem?_append_left lt,List.getElem?_append_left lt]

private theorem number_width (i : Nat) : (natBits i).length = 2*i.log2+3 := by
  simp only [natBits,List.length_append,List.length_replicate,List.length_cons,
    List.length_nil,List.length_map,List.length_range]
  omega

private theorem octets_width (bs : Bytes) :
    (octets bs).length = 2*bs.length.log2+3 + 8*bs.length := by
  have raw : (bs.flatMap fun b => (List.range 8).map b.toNat.testBit).length = 8*bs.length := by
    induction bs with
    | nil => rfl
    | cons b bs ih =>
      rw [List.flatMap_cons,List.length_append,List.length_map,List.length_range,ih,
        List.length_cons,Nat.mul_succ,Nat.add_comm]
  rw [octets,vectorBits,List.length_append,number_width,raw]

private theorem vector_entry {α : Type} (encode : α → Bits) {xs : List α}
    {x : α} (mem : x ∈ xs) :
    3 + (encode x).length ≤ (vectorBits encode xs).length := by
  rw [vectorBits,List.length_append,number_width]
  apply Nat.add_le_add (by omega)
  induction xs with
  | nil => cases mem
  | cons y ys ih =>
    rw [List.flatMap_cons,List.length_append]
    rcases List.mem_cons.mp mem with rfl | later
    · exact Nat.le_add_right _ _
    exact Nat.le_trans (ih later) (Nat.le_add_left _ _)

private theorem cert_vector {raw : Bytes} {cert : Spec.X509.Certificate} {xs : List Bytes}
    (mem : raw ∈ xs) (parsed : Spec.X509.decode raw = some cert) :
    336 ≤ (vectorBits octets xs).length := by
  have bytes := Authority.Cut.decode_minimum parsed
  have width := (Nat.le_log2 (by omega : raw.length ≠ 0)).mpr
    (show 2^5 ≤ raw.length by omega)
  have entry := vector_entry octets mem
  rw [octets_width] at entry
  omega

private theorem groups_width {gs : List NamedGroup} (pos : gs ≠ [])
    (supported : gs ⊆ supportedGroups) :
    14 ≤ (vectorBits (fun x => natBits x.toNat) gs).length := by
  obtain ⟨g,mem⟩ := List.exists_mem_of_ne_nil gs pos
  have width : 11 ≤ (natBits g.toNat).length := by
    have ok := supported mem
    simp only [supportedGroups,List.mem_cons,List.not_mem_nil,or_false] at ok
    rcases ok with rfl | rfl <;> decide
  exact Nat.le_trans (Nat.add_le_add_left width 3)
    (vector_entry (fun x : NamedGroup => natBits x.toNat) mem)

private theorem schemes_width (cfg : Config) :
    26 ≤ (vectorBits (fun x => natBits x.toNat) cfg.signatureAlgorithms).length := by
  obtain ⟨s,mem⟩ := List.exists_mem_of_ne_nil _ cfg.signatureAlgorithms_supported.1
  have width : 23 ≤ (natBits s.toNat).length := by
    have ok := cfg.signatureAlgorithms_supported.2 mem
    simp only [supportedSignatureAlgorithms,List.mem_cons,List.not_mem_nil,or_false] at ok
    rcases ok with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  exact Nat.le_trans (Nat.add_le_add_left width 3)
    (vector_entry (fun x : SignatureScheme => natBits x.toNat) mem)

public theorem public_minimum_at (env : Conditional.Environment d plan en q)
    {ω : Ω} (hw : d.law.support ω) : 763 ≤ (initialBits (d.publicInput ω)).length := by
  let p := d.publicInput ω
  have roots : p.cfg.anchors ≠ [] := by
    have eq : p.cfg.anchors = (en.book ω).roots := (env.trust ω hw).1
    rw [eq]
    exact env.enrollment.roots ω hw
  obtain ⟨root,rootMem⟩ := List.exists_mem_of_ne_nil _ roots
  obtain ⟨_,rootOk⟩ := Option.isSome_iff_exists.mp (p.cfg.anchors_parse _ rootMem)
  have anchors := cert_vector rootMem rootOk
  obtain ⟨_,grant,mem,name,_⟩ := env.enrollment.target ω hw
  obtain ⟨der,cert,has,parsed,_⟩ := (env.registry.handles ω hw).1 grant mem
  have certs : 336 ≤ (vectorBits octets p.publicCertificates).length :=
    cert_vector (List.mem_of_getElem? has) parsed
  have directory := vector_entry (fun d : Grant => octets d.name ++ natBits d.certificateIndex ++
    natBits d.start ++ natBits d.stop) mem
  have host : 11 ≤ (octets p.cfg.host).length := by
    have := p.cfg.host_length.1
    rw [octets_width]
    omega
  have groups := groups_width p.cfg.groups_supported.1 p.cfg.groups_supported.2
  have shares := groups_width p.cfg.keyShareGroups_sublist.1
    (fun _ h => p.cfg.groups_supported.2 (p.cfg.keyShareGroups_sublist.2.subset h))
  have schemes := schemes_width p.cfg
  change 763 ≤ (initialBits p).length
  change grant.name = p.cfg.host at name
  simp only [List.length_append,name,number_width] at directory
  rw [initialBits]
  simp only [List.length_append,number_width]
  unfold p at *
  omega

public theorem public_minimum (env : Conditional.Environment d plan en q)
    (u : Supported d plan q a z) : 763 ≤ (initialBits (d.publicInput u.val)).length :=
  public_minimum_at env u.property.1

public theorem public_hit {A : Type} (env : Conditional.Environment d plan en q)
    (i : Nat) (row : A → Supported d plan q a z) (base : Authority.Lookup.Code)
    (small : ∀ j ∈ accesses r, j < 763) :
    ∀ j ∈ accesses r, ∃ k, ∀ u bs, presentAt i (row u) = some bs →
      wire (gates (live i (row u)) base) k = wire bs j := by
  intro j hj
  refine ⟨base.length + (j+2),?_⟩
  intro u bs here
  have lt := Nat.lt_of_lt_of_le (small j hj) (public_minimum env (row u))
  exact (Authority.Lookup.wire_after (false :: true :: live i (row u)) base (j+2)).trans
    (public_pin env i (row u) here lt)

end TlsAuthentication.Foundations.Signatures.Order.Observed
