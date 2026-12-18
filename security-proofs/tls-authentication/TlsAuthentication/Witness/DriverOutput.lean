module

public import TlsAuthentication.Witness.DriverActions
import all TlsAuthentication.Witness.DriverActions
import all TlsAuthentication.Witness.Flight
import all TlsAuthentication.Witness.FlightSize
import all TlsAuthentication.Foundations.Framing
import all tls.Connection.Driver
import all tls.Connection.State
import all tls.Records.Keys
import all tls.Records.Output
import all tls.Records.Protection
import all tls.Messages.Authentication
import all tls.Messages.Session
import all tls.KeySchedule
import all tls.Wire
import all tls.ClientComp
import all Partial
import all HostComp

/-!
# The final client flight and both application keys

Execute the five final actions of the original driver. The compatibility
record adds six bytes and the protected Finished adds fifty-eight.
-/

namespace TlsAuthentication.Witness.Site.Driver
open Targets Foundations Spec.TlsConn Spec.TlsClient Spec.Tlsext
open Handshake (Client)
attribute [local irreducible] Spec.Tlsrecord.protect

private theorem finished_width (s : Session) (suite : s.suite = Direct.suite) :
    ((clientFinished s []).getD []).length = 36 := by
  obtain ⟨msg,h⟩ := Direct.client_finished_exists s
  rw [h,Option.getD_some]
  unfold clientFinished at h
  have len := Framing.hs_len h
  rw [len,Vector.length_toList,suite]
  rfl

private theorem seal_client (k : Secret) (suite : k.suite = Direct.suite)
    (msg : Bytes) (len : msg.length = 36) :
    let keys : TrafficKeys := ⟨k,0⟩
    ∃ raw, ∃ iv : 8 ≤ keys.iv.length,
      Spec.Tlsrecord.protect k.suite keys.key keys.iv iv 0 ContentType.handshake msg 0 =
        some raw ∧ raw.length = 58 := by
  let keys := TrafficKeys.mk k 0
  have kl : keys.key.length = 16 := by
    change (Spec.Tls13.writeKey k.suite k.secret).toList.length = _
    rw [Vector.length_toList,suite]
  have il : keys.iv.length = 12 := by
    change (Spec.Tls13.writeIv k.suite k.secret).toList.length = _
    rw [Vector.length_toList,suite]
    rfl
  have iv : 8 ≤ keys.iv.length := by omega
  obtain ⟨raw,ok⟩ := Direct.protect_exists _ _ msg iv kl il
    (by intro h; rw [h] at len; contradiction) (by rw [len]; decide) 0 (by decide)
  have size := Direct.packet_size _ _ _ _ _ _ ok
  refine ⟨raw,iv,?_,by omega⟩
  rw [suite]
  exact ok

private def ccsBytes := plaintext ContentType.change_cipher_spec ProtocolVersion.tls1_2 [1]

private theorem send_ccs (st : Client) (empty : st.transport.output = [])
    (ccs : st.records.sentChangeCipherSpec = false) :
    Effect (action .sendChangeCipherSpec) st ()
      {st with transport.output := ccsBytes, records.sentChangeCipherSpec := true} := by
  change Effect writeChangeCipherSpec st () _
  unfold writeChangeCipherSpec
  refine Effect.bind Effect.get ?_
  rw [ccs]
  rcases st with ⟨cfg,rng,stage,⟨input,exhausted,output⟩,records,received,alerts,status,events⟩
  change output = [] at empty
  subst output
  rfl

private theorem send_finished (st : Client) (k : Secret) (msg raw : Bytes)
    (write : st.records.writeKeys = some ⟨k,0⟩)
    (iv : 8 ≤ (TrafficKeys.mk k 0).iv.length)
    (sealed : Spec.Tlsrecord.protect k.suite (TrafficKeys.mk k 0).key
      (TrafficKeys.mk k 0).iv iv 0 ContentType.handshake msg 0 = some raw) :
    Effect (action (.send [msg])) st ()
      {st with transport.output := st.transport.output ++ raw, records.writeKeys := some ⟨k,1⟩} := by
  let next := {st with transport.output := st.transport.output ++ raw, records.writeKeys := some (TrafficKeys.mk k 1)}
  have single : appendRecord ContentType.handshake none st msg = some next := by
    simp only [appendRecord,write,iv,↓reduceDIte,sealed,Option.bind_eq_bind,Option.bind_some]
    rfl
  have fold : [msg].foldlM (appendRecord ContentType.handshake none) st = some next := by
    rw [List.foldlM_cons,single]
    rfl
  change Effect (writeHandshakeFlight [msg]) st () _
  unfold writeHandshakeFlight
  refine Effect.bind Effect.get ?_
  simp only [write, Option.isNone_some, Bool.false_and, Bool.false_eq_true, ↓reduceIte,fold]
  rfl

/-- Both application keys are installed after sending the client's
change_cipher_spec and protected Finished under its handshake key. -/
public theorem output_segment (st : Spec.TlsConn.State) (complete : Session)
    (suite : complete.suite = Direct.suite) (empty : st.transport.output = [])
    (ccs : st.records.sentChangeCipherSpec = false) :
    ∃ out : Bytes, out.length = 64 ∧
      Segment [.action .sendChangeCipherSpec (),
        .action (.setWriteKeys complete.clientHandshakeSecret) (),
        .action (.send [(clientFinished complete []).getD []]) (),
        .action (.setReadKeys complete.serverApplicationSecret) (),
        .action (.setWriteKeys complete.clientApplicationSecret) ()] st
        {st with
          transport.output := out
          records.readKeys := some ⟨complete.serverApplicationSecret,0⟩
          records.writeKeys := some ⟨complete.clientApplicationSecret,0⟩
          records.emptyRecords := 0
          records.sentChangeCipherSpec := true} := by
  let msg := (clientFinished complete []).getD []
  let k := complete.clientHandshakeSecret
  have ks : k.suite = Direct.suite := suite
  obtain ⟨raw,iv,sealed,len⟩ := seal_client k ks msg (finished_width complete suite)
  have size : (ccsBytes ++ raw).length = 64 := by
    rw [List.length_append,len]
    rfl
  let start := {st with transport.output := ccsBytes, records.sentChangeCipherSpec := true}
  let keyed := {start with records.writeKeys := some (TrafficKeys.mk k 0)}
  let sent := {keyed with transport.output := ccsBytes ++ raw, records.writeKeys := some (TrafficKeys.mk k 1)}
  let inbound := {sent with records.readKeys := some (TrafficKeys.mk complete.serverApplicationSecret 0), records.emptyRecords := 0}
  refine ⟨ccsBytes ++ raw,size,.act (send_ccs st empty ccs) ?_⟩
  refine .act (j := keyed) (by rfl) ?_
  refine .act (j := sent) (send_finished keyed k msg raw rfl iv sealed) ?_
  refine .act (j := inbound) (by rfl) ?_
  exact .act (by rfl) .nil

end TlsAuthentication.Witness.Site.Driver
