module

public import TlsAuthentication.Witness.Bounds
import all TlsAuthentication.Foundations.Framing
import all tls.Messages.ClientHello
import all tls.ClientComp
import all tls.Wire
import all tls.Wire.Presentation

/-!
# Fixed wire and circuit widths for the one-service deployment

The client configuration, fixed metadata, public certificate bytes and the
actual service credential determine all auxiliary-input widths. No execution
or delivery property is used to count those bits.
-/

namespace TlsAuthentication.Witness.Site
open Targets Foundations Spec.TlsConn Spec.Tlsext Calibration
attribute [local irreducible] law key secret credential publicKey bytes

/-- A sufficient DER length profile. Constraints refer to each certificate
output, before the configuration is projected to the public circuit input. -/
public structure CertificateWidths (issue : Issuer) (n m : Nat) : Prop where
  rootBound : n ≤ 65535
  leafBound : m ≤ 65535
  lengths : ∀ seed : Bytes, seed.length = 64 →
    (chain issue seed).root.length = n ∧ (chain issue seed).leaf.length = m

/-- The charged binary width of a self-delimiting byte string. -/
@[expose] public def octetWidth (n : Nat) := 2 * n.log2 + 3 + 8 * n

/-- The first packet is a 186-byte handshake with a five-byte record header.
The server flight length is determined separately by the responder. -/
@[expose] public def relayWidths (n m response : Nat) : Relay.Widths :=
  ⟨391 + octetWidth n + octetWidth m, 191, response⟩

private theorem octet_length (bs : Bytes) :
    (Circuit.octets bs).length = octetWidth bs.length := by
  have len (xs : Bytes) :
      (xs.flatMap fun b => (List.range 8).map b.toNat.testBit).length = 8 * xs.length := by
    induction xs with
    | nil => rfl
    | cons b bs ih =>
      rw [List.flatMap_cons, List.length_append, List.length_map, List.length_range,
        ih, List.length_cons]
      omega
  simp only [Circuit.octets, Circuit.vectorBits, Circuit.natBits, octetWidth,
    List.length_append, List.length_replicate, List.length_cons, List.length_nil,
    List.length_map, List.length_range, len]
  omega

private theorem octet_bound {n : Nat} (h : n ≤ 65535) : octetWidth n ≤ 524315 := by
  by_cases z : n = 0
  · subst n; decide +kernel
  have hlog := (Nat.log2_lt (n := n) (k := 16) z).mpr (by omega)
  unfold octetWidth
  omega

private theorem meta_lengths :
    octetWidth name.length = 97 ∧
    (Circuit.natBits NamedGroup.x25519.toNat).length = 11 ∧
    (Circuit.natBits SignatureScheme.ed25519.toNat).length = 25 ∧
    (Circuit.natBits epoch).length = 63 ∧
    (Circuit.natBits (epoch+1)).length = 63 ∧
    (Circuit.natBits 0).length = 3 ∧ (Circuit.natBits 1).length = 3 ∧
    (Circuit.natBits 2).length = 5 ∧ octetWidth 32 = 269 := by decide +kernel

variable (issue : Issuer) (r : Responder) {n m : Nat}

public theorem profile_width (valid : InventoryFor issue) (sizes : CertificateWidths issue n m)
    (response : Nat) (seed : Bytes) (hs : seed.length = 64) :
    (Circuit.initialBits (profile issue seed)).length = (relayWidths n m response).publicBits := by
  obtain ⟨hr,hl⟩ := sizes.lengths seed hs
  have decoded := (valid seed hs).readRoot
  obtain ⟨host, group, scheme, date, stop, zero, one, _, _⟩ := meta_lengths
  simp only [Circuit.initialBits, profile, config, grant, decoded, Option.isSome_some,
    ↓reduceIte, Circuit.vectorBits, List.length_cons, List.length_nil, List.flatMap_cons,
    List.flatMap_nil, List.length_append, octet_length, host, hr, hl, group, scheme, date,
    stop, zero, one, relayWidths]
  omega

public theorem public_bound (sizes : CertificateWidths issue n m) (response : Nat) :
    (relayWidths n m response).publicBits ≤ 2^24 := by
  have a := octet_bound sizes.rootBound
  have b := octet_bound sizes.leafBound
  unfold relayWidths
  dsimp only
  omega


private theorem ledger_length (c : Certificates) :
    (book c).publicBits.length = 11 + 4 * octetWidth c.root.length + octetWidth c.leaf.length := by
  obtain ⟨_, _, _, _, _, zero, one, two, _⟩ := meta_lengths
  simp only [Authority.publicBits, book, Circuit.vectorBits, List.length_cons, List.length_nil,
    List.flatMap_cons, List.flatMap_nil, List.length_append, octet_length, zero, one, two]
  omega

private theorem lookup_length (lookup : Key → Option Bytes) (d : Grant) (sk : Bytes)
    (found : lookup d.key = some sk) (len : sk.length = 32) :
    (Circuit.vectorBits (fun g : Grant => match lookup g.key with
      | none => [false] | some secretBytes => true :: Circuit.octets secretBytes) [d]).length = 273 := by
  obtain ⟨_, _, _, _, _, _, one, _, width⟩ := meta_lengths
  simp only [Circuit.vectorBits, List.length_cons, List.length_nil, List.flatMap_cons,
    List.flatMap_nil, List.length_append, found, octet_length, len, width, one]

private theorem disclosed_length (seed : Bytes) :
    (Circuit.vectorBits (fun d : Grant => match credential (secret seed) d.key with
      | none => [false] | some sk => true :: Circuit.octets sk) [grant seed]).length = 273 :=
  lookup_length (credential (secret seed)) (grant seed) (secret seed)
    (credential_found (derives seed)) (by unfold secret; simp)

/-- In addition to the public client input the authority game sees the exact
two-entry ledger and a 32-byte private credential behind the directory handle. -/
public theorem authority_width (valid : InventoryFor issue) (sizes : CertificateWidths issue n m)
    (ω : Tape) (hs : ω.1.1.length = 64) :
    (authorityInput (deployment issue r).game (enrollment issue).book ω).length =
      675 + 5 * octetWidth n + 2 * octetWidth m := by
  let seed := ω.1.1
  have pub := profile_width issue valid sizes 0 seed hs
  have aux := ledger_length (chain issue seed)
  obtain ⟨hr,hl⟩ := sizes.lengths seed hs
  rw [hr,hl] at aux
  change (Circuit.initialBits (profile issue seed) ++ (book (chain issue seed)).publicBits ++
    Circuit.vectorBits (fun d : Grant => match credential (secret seed) d.key with
      | none => [false] | some sk => true :: Circuit.octets sk) [grant seed]).length = _
  rw [List.length_append, List.length_append, pub, aux, disclosed_length, relayWidths]
  dsimp only
  omega

/-- This is exactly the material field of the existing Circuits obligation. -/
public theorem material_bound (valid : InventoryFor issue) (sizes : CertificateWidths issue n m) :
    ∀ seed : Bytes, seed.length = 64 →
      (authorityInput (deployment issue r).game (enrollment issue).book
        ((seed, []), [])).length + 96 ≤ resources.endpoint := by
  intro seed hs
  rw [authority_width issue r valid sizes _ hs]
  have a := octet_bound sizes.rootBound
  have b := octet_bound sizes.leafBound
  change _ ≤ 2^40
  omega

/-- Only the actual three circuit realizations remain once DER sizes are known. -/
public theorem circuits_of_widths (valid : InventoryFor issue) (sizes : CertificateWidths issue n m)
    (route : Cost.Routing (deployment issue r) (plan issue r) resources.endpoint)
    (signing : Cost.Signing (deployment issue r) (enrollment issue) resources.endpoint)
    (exchange : Cost.Exchange resources.endpoint) : Circuits issue r :=
  ⟨material_bound issue r valid sizes, route, signing, exchange⟩


/-- Unconditional dimension of the selected public ClientHello template. -/
public theorem template_size (root : Bytes) : firstHelloSize (config root) = 186 := by
  change 135 + 2 * 1 + 2 * 1 + name.length + ([NamedGroup.x25519].map entrySize).sum = 186
  decide +kernel

/-- The builder's big-step paths permit arbitrary action replies. On any path
where the second draw returns its requested 32 bytes, the exact width follows
from the original X25519 serializer, independently of the random byte values. -/
public theorem hello_size {root random sid bs : Bytes} {hello : Hello} {rest suffix : Trace}
    (len : sid.length = 32)
    (run : Runs (buildClientHello (config root))
      (.action (.draw .publicDrbg 32) random :: .action (.draw .publicDrbg 32) sid :: rest)
      (hello, bs) suffix) : bs.length = 186 := by
  unfold buildClientHello at run
  obtain ⟨_,_,draw,run⟩ := Runs.bind_iff.mp run
  cases Runs.perform_iff.mp draw
  obtain ⟨_,_,draw,run⟩ := Runs.bind_iff.mp run
  cases Runs.perform_iff.mp draw
  obtain ⟨keys,_,hk,run⟩ := Runs.bind_iff.mp run
  obtain ⟨_,_,_,run⟩ := Runs.bind_iff.mp run
  obtain ⟨⟨_,_⟩,_,ok,run⟩ := Runs.bind_iff.mp run
  cases run
  obtain ⟨_,eq⟩ := Framing.firstOffer_length (Framing.succeeds ok)
  have shares := Framing.shares_len (config root).keyShareGroups [] hk
  simp only [List.reverse_nil, List.map_nil, List.flatMap_nil, List.length_nil,
    Nat.zero_add] at shares
  rw [eq, len, shares]
  exact template_size root

/-- Count the bytes of the real TLS record serializer. This says nothing
about whether the driver reaches the write or a subsequent connection. -/
public theorem record_size (version : ProtocolVersion) {bs : Bytes} (h : bs.length = 186) :
    (Framing.handshakeRecord version bs).length = 191 := by
  rw [Framing.handshakeRecord_eq version bs (by omega)]
  simp only [plain, List.length_append, List.length_cons, List.length_nil, h]

end TlsAuthentication.Witness.Site
