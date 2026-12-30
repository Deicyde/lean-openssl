module

public import TlsAuthentication.Foundations.GenHashHelloWire
public import TlsAuthentication.Foundations.OfferPrice
public import TlsAuthentication.Foundations.ShareCasesReplay
import all TlsAuthentication.Foundations.GenHashHelloWire
import all TlsAuthentication.Foundations.CaptureWire
import all TlsAuthentication.Foundations.Framing
import all tls.Messages.ClientHello
import all tls.ClientComp

/-! # A fixed suffix of replayed draws fixes the first offer outside the nonce

Once the first 32 bytes are consumed, both builders see exactly the
same action results. This fixes the session identifier and every share,
including repeated groups.
-/

namespace TlsAuthentication.Foundations.Generator.Machine
open Targets Spec.TlsConn Spec.Tlsext Spec.TlsClient Recorder.Progress
open Origins.ShareCases (replay)

variable {cfg : Config} {bs bs' tail bytes bytes' : Bytes} {hello hello' : Hello}

private theorem cut_nonce (cfg : Config) (tail : Bytes) (len : bs.length = 32) :
    (replay (bs ++ tail) (schedule cfg)).map Receipt.event =
      .action (.draw .publicDrbg 32) bs ::
        (replay tail ((schedule cfg).drop 1)).map Receipt.event := by
  change Step.action (.draw .publicDrbg 32) ((bs ++ tail).take 32) ::
    (replay ((bs ++ tail).drop 32) ((schedule cfg).drop 1)).map Receipt.event = _
  rw [List.take_left' len,List.drop_left' len]

private theorem vec_bytes {v : Random} (read : vector32? bs = some v) : v.toList = bs := by
  unfold vector32? at read
  split at read
  · cases read
    simp only [Vector.toList_mk]
  · contradiction

private theorem after_nonce {t : Trace}
    (left : Runs (buildClientHello cfg) (.action (.draw .publicDrbg 32) bs :: t)
      (hello,bytes) [])
    (right : Runs (buildClientHello cfg) (.action (.draw .publicDrbg 32) bs' :: t)
      (hello',bytes') []) :
    bytes.take 6 = bytes'.take 6 ∧ bytes.drop 38 = bytes'.drop 38 ∧
      bytes = bytes.take 6 ++ bs ++ bytes.drop 38 := by
  unfold buildClientHello at left right
  obtain ⟨_,_,draw,left⟩ := Runs.bind_iff.mp left
  obtain ⟨_,_,draw',right⟩ := Runs.bind_iff.mp right
  cases Runs.perform_iff.mp draw
  cases Runs.perform_iff.mp draw'
  obtain ⟨_,_,sid,left⟩ := Runs.bind_iff.mp left
  obtain ⟨_,_,sid',right⟩ := Runs.bind_iff.mp right
  cases Option.some.inj ((Recorder.replay_eq sid).symm.trans (Recorder.replay_eq sid'))
  obtain ⟨_,_,shares,left⟩ := Runs.bind_iff.mp left
  obtain ⟨_,_,shares',right⟩ := Runs.bind_iff.mp right
  cases Option.some.inj ((Recorder.replay_eq shares).symm.trans (Recorder.replay_eq shares'))
  obtain ⟨_,_,vec,left⟩ := Runs.bind_iff.mp left
  obtain ⟨_,_,_,right⟩ := Runs.bind_iff.mp right
  obtain ⟨⟨_,_⟩,_,made,left⟩ := Runs.bind_iff.mp left
  obtain ⟨⟨_,_⟩,_,made',right⟩ := Runs.bind_iff.mp right
  cases left
  cases right
  obtain ⟨head,last,all⟩ := offer_nonce (Framing.succeeds made) (Framing.succeeds made')
  rw [vec_bytes (Framing.succeeds vec)] at all
  exact ⟨head,last,all⟩

public theorem hello_nonce (len : bs.length = 32) (len' : bs'.length = 32)
    (left : Runs (buildClientHello cfg)
      ((replay (bs ++ tail) (schedule cfg)).map Receipt.event) (hello,bytes) [])
    (right : Runs (buildClientHello cfg)
      ((replay (bs' ++ tail) (schedule cfg)).map Receipt.event) (hello',bytes') []) :
    bytes.take 6 = bytes'.take 6 ∧ bytes.drop 38 = bytes'.drop 38 ∧
      bytes = bytes.take 6 ++ bs ++ bytes.drop 38 := by
  rw [cut_nonce cfg tail len] at left
  rw [cut_nonce cfg tail len'] at right
  exact after_nonce left right

end TlsAuthentication.Foundations.Generator.Machine
