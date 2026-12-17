module

public import TlsAuthentication.Foundations.Randomness
import all tls.Messages.ClientHello
import all tls.ClientComp
import all tls.Records.Output
import all tls.Records.Protection
import all tls.Wire
import all tls.Wire.Presentation
import all Endian
import all EndianTheorems
import all Notation
import all MlKem
import all tls.Connection.State
import all HostComp
import all Partial

/-!
# Finite first-ClientHello size check

The pinned driver sends the first ClientHello in one plaintext record. Retry
messages use a separate fragmentation path. Check the public configuration
before running the client. Neither the network nor the result of connect is
an input to this check.
-/

namespace TlsAuthentication.Foundations
open Targets Spec.TlsConn Spec.Tlsext

/-- The encoded key-share entry includes a group and a two-byte length. -/
@[expose] public def entrySize (g : NamedGroup) : Nat :=
  4 + if g = NamedGroup.X25519MLKEM768 then Spec.X25519MlKem768.clientShareLength else 32

/-- Includes the four-byte handshake header and the 32-byte session ID.
Each repeated group and signature scheme is charged, even if identical. -/
@[expose] public def firstHelloSize (cfg : Config) : Nat :=
  135 + 2 * cfg.groups.length + 2 * cfg.signatureAlgorithms.length + cfg.host.length +
    (cfg.keyShareGroups.map entrySize).sum

/-- All supported profiles fit a *single* initial plaintext record. -/
@[expose] public def FramingSafe {Ω S : Type} (d : Deployment Ω S) : Prop :=
  ∀ ω, d.law.support ω → firstHelloSize (d.publicInput ω).cfg ≤ Spec.Tlsrecord.maxPlaintextLength

namespace Framing

/-- A short, purely public sufficient check for the current two groups and
nine supported schemes. The size test itself also accepts larger lists. -/
public theorem standard_size (cfg : Config) (groups : cfg.groups.length ≤ 2)
    (schemes : cfg.signatureAlgorithms.length ≤ 9) :
    firstHelloSize cfg ≤ Spec.Tlsrecord.maxPlaintextLength := by
  have perList (gs : List NamedGroup) : (gs.map entrySize).sum ≤ 1220 * gs.length := by
    induction gs with
    | nil => exact Nat.le_refl _
    | cons g gs ih =>
      have single : entrySize g ≤ 1220 := by unfold entrySize; split <;> decide +kernel
      rw [List.map_cons, List.sum_cons, List.length_cons]
      omega
  have len := cfg.keyShareGroups_sublist.2.length_le
  have shares := perList cfg.keyShareGroups
  have host := cfg.host_length.2
  unfold firstHelloSize Spec.Tlsrecord.maxPlaintextLength
  omega

/-- Regression for the audit's wrapped first offer. A repeated supported
scheme still consumes two bytes per occurrence. -/
public theorem wrapped_profile (cfg : Config)
    (groups : cfg.groups = [NamedGroup.x25519])
    (keys : cfg.keyShareGroups = [NamedGroup.x25519])
    (schemes : cfg.signatureAlgorithms = List.replicate 32681 SignatureScheme.ed25519)
    (host : cfg.host = [97]) :
    firstHelloSize cfg = 65536 ∧ ¬ firstHelloSize cfg ≤ Spec.Tlsrecord.maxPlaintextLength := by
  unfold firstHelloSize
  rw [groups, keys, schemes, host, List.length_replicate]
  decide +kernel

/-- Use the pinned serializer, including its UInt16 conversion. -/
public def handshakeRecord (version : ProtocolVersion) (body : Bytes) : Bytes :=
  plaintext ContentType.handshake version body

private theorem encode16 (v : UInt16) :
    Codec.encode v = [UInt8.ofNat (v.toNat / 256), UInt8.ofNat v.toNat] := by
  change Spec.Endian.beFixedBytes 2 ⟨v.toNat, _⟩ = _
  simp only [Spec.Endian.beFixedBytes, Spec.Endian.leFixedBytes, List.reverse_cons,
    List.reverse_nil, List.nil_append, List.cons_append, UInt8.size]
  rw [show ∀ n : Nat, UInt8.ofNat (n % 256) = UInt8.ofNat n from fun _ => UInt8.ofNat_mod_size,
      show ∀ n : Nat, UInt8.ofNat (n % 256) = UInt8.ofNat n from fun _ => UInt8.ofNat_mod_size]

public theorem handshakeRecord_eq (version : ProtocolVersion) (body : Bytes)
    (small : body.length < 65536) :
    handshakeRecord version body = plain ContentType.handshake version body := by
  change [ContentType.handshake] ++ (Codec.encode version ++ Codec.encode (UInt16.ofNat body.length))
    ++ body = _
  rw [encode16, encode16, UInt16.toNat_ofNat', Nat.mod_eq_of_lt small]
  rfl

public theorem prepend (version : ProtocolVersion) (body : Bytes)
    (small : body.length ≤ Spec.Tlsrecord.maxPlaintextLength)
    {more msgs : Bytes} (rest : ClearRecords more msgs) :
    ClearRecords (handshakeRecord version body ++ more) (body ++ msgs) := by
  have h := Nat.lt_of_le_of_lt small (by decide : Spec.Tlsrecord.maxPlaintextLength < 65536)
  rw [handshakeRecord_eq version body h]
  exact .handshake h rest

private theorem items_of {α : Type} [Codec α] {lo hi : Nat} {xs : List α}
    {v : Vec α lo hi} (h : vectorOf? xs = some v) : v.items = xs := by
  unfold vectorOf? at h
  split at h
  · cases h; rfl
  · contradiction

private theorem vec_len {α : Type} [Codec α] {lo hi : Nat} (v : Vec α lo hi) :
    (Codec.encode v).length = lengthFieldWidth hi + (v.items.flatMap Codec.encode).length := by
  change (v.encode).length = _
  unfold Vec.encode
  rw [List.length_append, Spec.Endian.length_beFixedBytes]
  rfl

private theorem uint8s (xs : Bytes) : xs.flatMap Codec.encode = xs :=
  List.flatMap_singleton' xs

private theorem uint16s (xs : List UInt16) : (xs.flatMap Codec.encode).length = 2 * xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.flatMap_cons, List.length_append, ih, encode16]
    simp only [List.length_cons, List.length_nil]
    omega

private theorem ext_len {e : Extension} {t : ExtensionType} {data : Bytes}
    (h : extension t data = some e) : (Codec.encode e).length = 4 + data.length := by
  obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp h
  change (Codec.encode t ++ Codec.encode v).length = _
  rw [List.length_append, encode16, vec_len, items_of hv, uint8s]
  rw [show lengthFieldWidth (2^16-1) = 2 by decide +kernel]
  simp only [List.length_cons, List.length_nil]
  omega

private theorem hs_len {data bs : Bytes} {t : HandshakeType}
    (h : handshake? t data = some bs) : bs.length = 4 + data.length := by
  obtain ⟨v, hv, rfl⟩ := Option.map_eq_some_iff.mp h
  change ([t] ++ Codec.encode v).length = _
  rw [List.length_append, vec_len, items_of hv, uint8s]
  rw [show lengthFieldWidth (2^24-1) = 3 by decide +kernel]
  simp only [List.length_cons, List.length_nil]
  omega

private theorem size_vec8 {lo hi : Nat} {xs : Bytes} {v : Vec UInt8 lo hi}
    (h : vectorOf? xs = some v) :
    (Codec.encode v).length = lengthFieldWidth hi + xs.length := by
  rw [vec_len, items_of h, uint8s]

private theorem size_vec16 {lo hi : Nat} {xs : List UInt16} {v : Vec UInt16 lo hi}
    (h : vectorOf? xs = some v) :
    (Codec.encode v).length = lengthFieldWidth hi + 2 * xs.length := by
  rw [vec_len, items_of h, uint16s]

private theorem payload_len (ch : ClientHello) (ext : Vec Extension 0 (2^16-1))
    (he : ch.extensions = some ext) :
    ch.encode.length = 2 + (32 + ((Codec.encode ch.legacy_session_id).length +
      ((Codec.encode ch.cipher_suites).length + (Codec.encode ch.legacy_compression_methods).length))) +
      (Codec.encode ext).length := by
  unfold ClientHello.encode
  rw [he]
  change ((Codec.encode ch.legacy_version ++ (ch.random.toList ++
    (Codec.encode ch.legacy_session_id ++ (Codec.encode ch.cipher_suites ++
      Codec.encode ch.legacy_compression_methods)))) ++ Codec.encode ext).length = _
  simp only [List.length_append, encode16, Vector.length_toList, List.length_cons, List.length_nil]

public def firstOffer (cfg : Config) (random : Random) (sid : Bytes) (shares : List KeyShareEntry) :=
  makeOffer cfg random sid shares none

set_option maxHeartbeats 1000000 in
public theorem firstOffer_length {cfg : Config} {random : Random} {sid : Bytes}
    {shares : List KeyShareEntry} {hello : ClientHello} {bs : Bytes}
    (h : firstOffer cfg random sid shares = some (hello, bs)) :
    sid.length ≤ 32 ∧
    bs.length = 103 + sid.length + 2 * cfg.groups.length + 2 * cfg.signatureAlgorithms.length +
      cfg.host.length + (shares.flatMap Codec.encode).length := by
  unfold firstOffer makeOffer at h
  obtain ⟨groups,hg,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨schemes,hs,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨versions,hv,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨entries,hk,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨host,hn,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨names,hl,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨cookie,hcookie,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨tls12,h12,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨g,eg,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨s,es,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨v,ev,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨p,ep,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨k,ek,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨n,en,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨session,hid,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨suites,hcs,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨compression,hcm,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨ext,he,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨bytes,hb,h⟩ := Option.bind_eq_some_iff.mp h
  cases h
  have a := hs_len hb
  rw [payload_len _ ext rfl] at a
  have maxLen := session.le_ceiling
  rw [items_of hid, uint8s] at maxLen
  refine ⟨maxLen, ?_⟩
  clear hb
  have old : (tls12.flatMap Codec.encode).length = 12 := by
    have eq := congrArg (fun o : Option (List Extension) =>
      ((o.getD []).flatMap Codec.encode).length) h12
    exact eq.symm.trans (by decide +kernel)
  have sizeg : (Codec.encode g).length = 4 + (Codec.encode groups).length := ext_len eg
  have sizes : (Codec.encode s).length = 4 + (Codec.encode schemes).length := ext_len es
  have sizev : (Codec.encode v).length = 4 + (Codec.encode versions).length := ext_len ev
  have sizek : (Codec.encode k).length = 4 + (Codec.encode entries).length := ext_len ek
  have sizen : (Codec.encode n).length = 4 + (Codec.encode names).length := ext_len en
  have one : (Codec.encode ({ name_type := NameType.host_name, name := host } : ServerName)).length =
      1 + (Codec.encode host).length := List.length_append
  cases hcookie
  dsimp only at a
  rw [a, size_vec8 hid, size_vec8 hcm, vec_len suites, items_of hcs,
    vec_len ext, items_of he]
  simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.length_append,
    sizeg, sizes, sizev, sizek, sizen, ext_len ep, old, size_vec16 hg, size_vec16 hs,
    size_vec16 hv, vec_len entries, items_of hk, vec_len names, items_of hl, one, size_vec8 hn,
    List.length_cons, List.length_nil]
  rw [show (cipherSuites.flatMap Codec.encode).length = 6 by decide +kernel,
    show lengthFieldWidth 32 = 1 by decide +kernel,
    show lengthFieldWidth (2^8-1) = 1 by decide +kernel,
    show lengthFieldWidth 254 = 1 by decide +kernel,
    show lengthFieldWidth (2^16-2) = 2 by decide +kernel,
    show lengthFieldWidth (2^16-1) = 2 by decide +kernel]
  omega


private theorem succeeds {α : Type} {x : Option α} {a : α} {xs ys : Trace}
    (h : Runs (orInternal x) xs a ys) : x = some a := by
  cases x with
  | none => cases h
  | some x => cases h; rfl

private theorem entry_len {group : NamedGroup} {width : Nat} {share : Vector UInt8 width}
    {entry : Vec UInt8 1 (2^16-1)}
    (h : vectorOf? share.toList = some entry) :
    (Codec.encode (⟨group, entry⟩ : KeyShareEntry)).length = 4 + width := by
  change (Codec.encode group ++ Codec.encode entry).length = _
  rw [List.length_append, encode16, size_vec8 h, Vector.length_toList,
    show lengthFieldWidth (2^16-1) = 2 by decide +kernel]
  simp only [List.length_cons, List.length_nil]
  omega

private theorem share_len {group : NamedGroup} {xs ys : Trace}
    {result : KeyShareEntry × PrivateKey} (h : Runs (keyShare group) xs result ys) :
    (Codec.encode result.1).length = entrySize group := by
  unfold keyShare at h
  split at h
  · rename_i hg
    obtain ⟨_,_,_,h⟩ := Runs.bind_iff.mp h
    obtain ⟨_,_,_,h⟩ := Runs.bind_iff.mp h
    obtain ⟨_,_,_,h⟩ := Runs.bind_iff.mp h
    split at h
    · cases h
    · obtain ⟨_,_,_,h⟩ := Runs.bind_iff.mp h
      obtain ⟨_,_,_,h⟩ := Runs.bind_iff.mp h
      split at h
      · obtain ⟨_,_,he,h⟩ := Runs.bind_iff.mp h
        obtain ⟨rfl,_⟩ := Runs.pure_iff.mp h
        rw [entrySize, ite_eq_left (eq_of_beq hg)]
        exact entry_len (succeeds he)
      · cases h
  · rename_i hg
    split at h
    · obtain ⟨_,_,_,h⟩ := Runs.bind_iff.mp h
      obtain ⟨_,_,_,h⟩ := Runs.bind_iff.mp h
      obtain ⟨_,_,he,h⟩ := Runs.bind_iff.mp h
      obtain ⟨rfl,_⟩ := Runs.pure_iff.mp h
      rw [entrySize, ite_eq_right (fun e => hg (beq_iff_eq.mpr e))]
      exact entry_len (succeeds he)
    · cases h

private theorem shares_len (groups : List NamedGroup) (saved : List (KeyShareEntry × PrivateKey))
    {xs ys : Trace} {keys : List (KeyShareEntry × PrivateKey)}
    (h : Runs (List.mapM.loop keyShare groups saved) xs keys ys) :
    ((keys.map Prod.fst).flatMap Codec.encode).length =
      ((saved.reverse.map Prod.fst).flatMap Codec.encode).length + (groups.map entrySize).sum := by
  induction groups generalizing saved xs with
  | nil =>
    obtain ⟨rfl, _⟩ := Runs.pure_iff.mp h
    simp
  | cons group groups ih =>
    obtain ⟨key,_,hk,rest⟩ := Runs.bind_iff.mp h
    rw [ih (key :: saved) rest]
    simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil,
      List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.length_append,
      share_len hk, List.length_nil, List.sum_cons]
    omega

/-- The pinned initial builder respects the static size bound, for *every*
successful trace of that builder, without a handshake success premise. -/
public theorem initial_size {cfg : Config} {hello : Hello} {bs : Bytes} {xs ys : Trace}
    (h : Runs (buildClientHello cfg) xs (hello, bs) ys) : bs.length ≤ firstHelloSize cfg := by
  unfold buildClientHello at h
  obtain ⟨_,_,_,h⟩ := Runs.bind_iff.mp h
  obtain ⟨_,_,_,h⟩ := Runs.bind_iff.mp h
  obtain ⟨keys,_,hk,h⟩ := Runs.bind_iff.mp h
  obtain ⟨_,_,_,h⟩ := Runs.bind_iff.mp h
  obtain ⟨⟨offer,bytes⟩,_,ok,h⟩ := Runs.bind_iff.mp h
  cases h
  obtain ⟨limit, eq⟩ := firstOffer_length (succeeds ok)
  have size := shares_len cfg.keyShareGroups [] hk
  simp only [List.reverse_nil, List.map_nil, List.flatMap_nil, List.length_nil, Nat.zero_add] at size
  unfold firstHelloSize
  rw [eq, size]
  omega

/-- Prepend the real unfragmented first ClientHello to a clear-record
interpretation of any suffix, including a subsequent compatibility CCS. -/
public theorem record_initial {Ω S : Type} {d : Deployment Ω S} (safe : FramingSafe d)
    {ω : Ω} (hw : d.law.support ω) (version : ProtocolVersion)
    {hello : Hello} {bs more msgs : Bytes} {xs ys : Trace}
    (h : Runs (buildClientHello (d.publicInput ω).cfg) xs (hello, bs) ys)
    (rest : ClearRecords more msgs) :
    ClearRecords (handshakeRecord version bs ++ more) (bs ++ msgs) :=
  prepend version bs (Nat.le_trans (initial_size h) (safe ω hw)) rest

/-- One invocation of the actual writer before CCS or key installation.
Its output is appended to the BIO, leaving the rest of the state unchanged. -/
public theorem first_write (env : Env) (st : State) (body : Bytes)
    (unset : st.records.writeKeys = none) (initial : st.records.sentChangeCipherSpec = false) :
    ((writeHandshakeFlight [body]).run.run env).run st =
      pure (.ok (), { st with
        transport.output := st.transport.output ++ handshakeRecord st.records.version body }) := by
  cases st with
  | mk config rng stage transport records received alerts status events =>
    cases records
    dsimp only at unset initial
    cases unset
    cases initial
    rfl

/-- Connect the original offer builder and writer to the recorder, including
the complete record header, even if no connection is ultimately accepted. -/
public theorem initial_frame {Ω S : Type} {d : Deployment Ω S} (safe : FramingSafe d)
    {ω : Ω} (hw : d.law.support ω) (env : Env) (st : State)
    (unset : st.records.writeKeys = none) (initial : st.records.sentChangeCipherSpec = false)
    {hello : Hello} {bs : Bytes} {xs ys : Trace}
    (h : Runs (buildClientHello (d.publicInput ω).cfg) xs (hello, bs) ys) :
    ∃ packet, ClearRecords packet bs ∧
      ((writeHandshakeFlight [bs]).run.run env).run st =
        pure (.ok (), { st with transport.output := st.transport.output ++ packet }) := by
  refine ⟨handshakeRecord st.records.version bs, ?_, first_write env st bs unset initial⟩
  simpa only [List.append_nil] using record_initial safe hw st.records.version h .nil

end Framing
end TlsAuthentication.Foundations
