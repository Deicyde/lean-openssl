module

public import TlsAuthentication.Foundations.SessionGeneralKeys
import all TlsAuthentication.Foundations.SessionGeneralKeys
import all TlsAuthentication.Foundations.CaptureWire
import all TlsAuthentication.Foundations.Framing
import all TlsAuthentication.Foundations.SignatureTag
import all TlsAuthentication.Handshake
import all tls.ClientComp
import all tls.Messages.ClientHello
import all tls.Messages.HelloChecks
import all tls.Wire
import all tls.WireTheorems
import all tls.Wire.Presentation
import all tls.Wire.PresentationTheorems

/-!
# Advertised groups in the first ClientHello

The supported groups are decoded from the first extension and the
key-share groups from the actual generated entries. Both lists preserve
their configured order and multiplicity.
-/

namespace TlsAuthentication.Foundations.Generator.Machine
open Targets Experiment Composition Spec.TlsConn Spec.TlsClient Spec.Tlsext Spec.Tlsext.Presentation

local instance : LawfulCodec NamedGroupList :=
  LawfulCodec.ofFields (β := NamedGroupList) (·.named_group_list)
    (⟨·⟩) (fun _ => rfl) (fun _ => rfl)

private theorem group_extension {ch : ClientHello} {g : NamedGroupList}
    (h : extensionData ch.extensionList ExtensionType.supported_groups = some (Codec.encode g)) :
    offeredGroups ch = g.named_group_list.items := by
  rw [offeredGroups,h]
  simp only [Option.bind_some,(LawfulCodec.decodeExact_eq_some_iff _ g).mpr rfl,
    Option.map_some,Option.getD_some]

private theorem groups_decoded {cfg : Config} {random : Random} {sid : Bytes}
    {shares : List KeyShareEntry} {ch : ClientHello} {bs : Bytes}
    (made : makeOffer cfg random sid shares none = some (ch,bs)) :
    offeredGroups ch = cfg.groups := by
  unfold makeOffer at made
  obtain ⟨groups,encoded,h⟩ := Option.bind_eq_some_iff.mp made
  iterate 7 obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨group,eg,h⟩ := Option.bind_eq_some_iff.mp h
  iterate 8 obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨ext,he,h⟩ := Option.bind_eq_some_iff.mp h
  obtain ⟨_,_,h⟩ := Option.bind_eq_some_iff.mp h
  cases h
  have head (xs : List Extension) :
      extensionData (group :: xs) ExtensionType.supported_groups =
        some group.extension_data.items := by
    simp [extensionData,List.find?,(Signatures.ext_eq eg).1]
  refine Eq.trans (group_extension (g := ⟨groups⟩) ?_) (Framing.items_of encoded)
  simp only [ClientHello.extensionList,Option.map_some,Option.getD_some,Framing.items_of he,
    List.append_assoc,List.cons_append,List.nil_append]
  rw [head,(Signatures.ext_eq eg).2]

public theorem first_groups {cfg : Config} {t tail : Trace} {first : Hello} {out : Bytes}
    (built : Runs (buildClientHello cfg) t (first,out) tail) :
    offeredGroups first.first = cfg.groups ∧
      (offeredShares first.first).map KeyShareEntry.group = cfg.keyShareGroups := by
  unfold buildClientHello at built
  obtain ⟨_,_,_,built⟩ := Runs.bind_iff.mp built
  obtain ⟨_,_,_,built⟩ := Runs.bind_iff.mp built
  obtain ⟨_,_,shares,built⟩ := Runs.bind_iff.mp built
  obtain ⟨_,_,_,built⟩ := Runs.bind_iff.mp built
  obtain ⟨⟨_,_⟩,_,ok,last⟩ := Runs.bind_iff.mp built
  obtain ⟨eq,_⟩ := Runs.pure_iff.mp last
  cases eq
  have made := Framing.succeeds ok
  refine ⟨groups_decoded made,?_⟩
  dsimp only
  rw [Origins.shares_decoded made]
  exact Recorder.key_groups cfg.keyShareGroups [] shares

end TlsAuthentication.Foundations.Generator.Machine
