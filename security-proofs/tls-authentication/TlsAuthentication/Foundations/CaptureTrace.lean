module

public import TlsAuthentication.Foundations.CaptureFlight
public import TlsAuthentication.Foundations.CaptureQuiet
import all TlsAuthentication.Foundations.CaptureWire
import all TlsAuthentication.Handshake
import all tls.ClientComp
import all tls.Messages.ClientHello
import all tls.Messages.Session
import all tls.Messages.KeyExchange
import all tls.Messages.Authentication
import all tls.Client
import all tls.Wire
import all tls.Wire.Presentation

/-! # The actual protocol trace determines the negotiated wire and checked flight -/

namespace TlsAuthentication.Targets.Recorder
open Spec.TlsConn Spec.Tlsext Spec.TlsClient

variable {b : Wire} {cfg : Config} {w : Flight} {t u : Trace}

private theorem hello_traffic {offer : Hello} (h : b.Hellos cfg t offer u) :
    Wire.traffic t = [.action (.send [Wire.bytes b.clientHello]) ()] ++
      b.retry.toList.flatMap (fun p =>
        [.incoming p.1, .action (.send [Wire.bytes p.2]) ()]) ++
      [.incoming b.serverHello] ++ Wire.traffic u := by
  obtain ⟨first,tail,built,retry⟩ := h
  rw [Quiet.first _ built]
  cases again : b.retry with
  | none =>
    rw [again] at retry
    rw [retry.1]
    rfl
  | some pair =>
    obtain ⟨hrr,second⟩ := pair
    rw [again] at retry
    obtain ⟨result,rest,eq,_,sent⟩ := retry
    rw [eq]
    change Step.action (.send [Wire.bytes b.clientHello]) () :: Step.incoming hrr ::
      Wire.traffic rest = _
    rw [Quiet.second _ _ _ sent]
    rfl

private theorem incoming (m : Incoming) (xs : Trace) :
    Wire.traffic (.incoming m :: xs) = .incoming m :: Wire.traffic xs := rfl

private theorem tick (n : Nat) (xs : Trace) :
    Wire.traffic (.action .now n :: xs) = Wire.traffic xs := rfl

private theorem install (secret : Secret) (xs : Trace) :
    Wire.traffic (.action (.setReadKeys secret) () :: xs) = Wire.traffic xs := rfl

/-- No other handshake traffic can be hidden inside a certificate path,
verification, key generation or retry computation. -/
public theorem records_of_checks (checked : w.CheckedAt cfg (fun xs =>
      PostHello w.before t xs ∧ b.Negotiated cfg t w.before xs))
    (cert : b.certificate = w.certificate) (sig : b.signature = w.signature)
    (fin : b.finished = w.finished) : b.Records t := by
  obtain ⟨_,_,_,_,_,_,_,cc,cf,_,⟨_,neg⟩,accept,auth⟩ := checked
  obtain ⟨_,_,offers,_,_,_⟩ := neg
  refine ⟨cc ++ [cf], ?_⟩
  rw [hello_traffic offers]
  unfold Wire.exchanges
  cases req : b.request <;> simp only [Option.toList_none, Option.toList_some,
    List.map_nil, List.map_cons, List.nil_append, List.cons_append, install, incoming,
    tick, Quiet.certificate accept, Quiet.signature auth, cert, sig, fin, List.append_assoc]
  all_goals rfl

private theorem decoded_offer {bs : Bytes} {ch : ClientHello}
    (h : clientHelloMessage bs = some ch) :
    ∃ m : Handshake, m.msg_type = HandshakeType.client_hello ∧ bs = Wire.bytes m := by
  obtain ⟨m,tag,_,eq⟩ := (clientHelloMessage_eq_some_iff _ _).mp h
  exact ⟨m,tag,eq.symm.trans (Witness.Site.Direct.encoded m)⟩

private theorem first_offer {bs : Bytes} {z : Hello}
    (h : Runs (buildClientHello cfg) t (z,bs) u) :
    ∃ m : Handshake, m.msg_type = HandshakeType.client_hello ∧ bs = Wire.bytes m := by
  have got := readFirst_eq h
  unfold readFirst at got
  obtain ⟨_,parsed,_⟩ := Option.bind_eq_some_iff.mp got
  exact decoded_offer parsed

private theorem second_offer {bs : Bytes} {z a : Hello} {r : ServerHello}
    (h : Runs (buildClientHello2 cfg a r) t (z,bs) u) :
    ∃ m : Handshake, m.msg_type = HandshakeType.client_hello ∧ bs = Wire.bytes m := by
  have got := readSecond_eq h
  unfold readSecond at got
  obtain ⟨_,parsed,_⟩ := Option.bind_eq_some_iff.mp got
  exact decoded_offer parsed

private def Begins (cfg : Config) (t : Trace) (h : Hello) (server : Incoming) (rest : Trace) :
    Prop :=
  ∃ (first : Handshake) (retry : Option (Incoming × Handshake)),
    first.msg_type = HandshakeType.client_hello ∧
    (∀ r m, retry = some (r,m) →
      r.msg_type = HandshakeType.server_hello ∧ m.msg_type = HandshakeType.client_hello) ∧
    ∀ ee req cert cv fin, (Wire.mk first retry server ee req cert cv fin).Hellos cfg t h rest

private theorem Begins.suffix {z : Hello} {m : Incoming} (h : Begins cfg t z m u) :
    Step.incoming m :: u <:+ t := by
  obtain ⟨first,retry,_,_,proof⟩ := h
  obtain ⟨_,tail,built,more⟩ := proof m none m m m
  obtain ⟨pre,eq⟩ := built.suffix
  have suff : tail <:+ t := eq ▸
    (List.suffix_cons _ _).trans (List.suffix_append _ _)
  cases retry with
  | none => exact (show tail = Step.incoming m :: u from more.1) ▸ suff
  | some pair =>
    obtain ⟨r,second⟩ := pair
    obtain ⟨_,_,rfl,_,built'⟩ := more
    obtain ⟨_,eq'⟩ := built'.suffix
    rw [eq'] at suff
    exact (List.suffix_cons _ _).trans ((List.suffix_append _ _).trans
      ((List.suffix_cons _ _).trans ((List.suffix_cons _ _).trans suff)))

private def AtCert (cfg : Config) (t : Trace) (s : Session) (xs : Trace) : Prop :=
  ∃ (a : Handshake) (r : Option (Incoming × Handshake)) (reply ee : Incoming)
      (req : Option Incoming),
    a.msg_type = HandshakeType.client_hello ∧
    (∀ hrr second, r = some (hrr,second) →
      hrr.msg_type = HandshakeType.server_hello ∧ second.msg_type = HandshakeType.client_hello) ∧
    reply.msg_type = HandshakeType.server_hello ∧ ee.msg_type = HandshakeType.encrypted_extensions ∧
    (∀ msg, req = some msg → msg.msg_type = HandshakeType.certificate_request) ∧
    ∀ cert cv fin, (Wire.mk a r reply ee req cert cv fin).Negotiated cfg t s xs

private theorem negotiated {z : Hello} {reply ee : Incoming} {initial s : Session}
    {req : Option Incoming} {xs : Trace}
    (start : Begins cfg t z reply
      ([.action (.setReadKeys initial.serverHandshakeSecret) (), .incoming ee] ++
        req.toList.map Step.incoming ++ xs))
    (tag : reply.msg_type = HandshakeType.server_hello)
    (ext : ee.msg_type = HandshakeType.encrypted_extensions)
    (reqTag : ∀ m, req = some m → m.msg_type = HandshakeType.certificate_request)
    (read : Runs (readServerHello z reply)
      ([.action (.setReadKeys initial.serverHandshakeSecret) (), .incoming ee] ++
        req.toList.map Step.incoming ++ xs) initial
      ([.action (.setReadKeys initial.serverHandshakeSecret) (), .incoming ee] ++
        req.toList.map Step.incoming ++ xs))
    (ok : readEncryptedExtensions initial ee = .ok (initial.record ee))
    (last : match req with
      | none => s = initial.record ee
      | some m => readCertificateRequest (initial.record ee) m = .ok s) :
    AtCert cfg t s xs := by
  obtain ⟨a,r,ha,hr,begins⟩ := start
  refine ⟨a,r,reply,ee,req,ha,hr,tag,ext,reqTag,?_⟩
  intro cert cv fin
  exact ⟨z,initial,begins _ _ _ _ _,read,ok,last⟩

private theorem pack (h : w.CheckedAt cfg (fun xs =>
      PostHello w.before t xs ∧ AtCert cfg t w.before xs)) :
    ∃ b : Wire, b.Valid ∧ b.Records t ∧ b.certificate = w.certificate ∧
      b.signature = w.signature ∧ b.finished = w.finished ∧
      w.CheckedAt cfg (fun xs => PostHello w.before t xs ∧ b.Negotiated cfg t w.before xs) := by
  obtain ⟨ct,st,ft,ends,mac,cs,ss,cc,cf,finish,⟨post,order⟩,path,verify⟩ := h
  obtain ⟨a,r,reply,ee,req,ha,hr,sh,ext,request,ready⟩ := order
  let b := Wire.mk a r reply ee req w.certificate w.signature w.finished
  have checks : w.CheckedAt cfg (fun xs =>
      PostHello w.before t xs ∧ b.Negotiated cfg t w.before xs) :=
    ⟨ct,st,ft,ends,mac,cs,ss,cc,cf,finish,⟨post,ready _ _ _⟩,path,verify⟩
  exact ⟨b,⟨ha,hr,sh,ext,request,ct,st,ft,ends⟩,
    records_of_checks checks rfl rfl rfl,rfl,rfl,rfl,checks⟩

set_option maxHeartbeats 1200000 in
/-- For the whole original handshake, including a possible retry and
CertificateRequest, the same ordered trace fixes the selected wire,
the negotiated private session and each certificate, signature and
Finished check. No wire records or successful server run are premises. -/
public theorem handshake_trace (h : Runs (handshake cfg) t () []) :
    ∃ (w : Flight) (b : Wire), b.Valid ∧ b.Records t ∧ b.certificate = w.certificate ∧
      b.signature = w.signature ∧ b.finished = w.finished ∧
      w.CheckedAt cfg (fun xs => PostHello w.before t xs ∧ b.Negotiated cfg t w.before xs) := by
  unfold handshake at h
  obtain ⟨⟨hello, bs⟩, _, hb, send₁⟩ := Runs.bind_iff.mp h
  obtain ⟨_, _, sent₁, getReply⟩ := Runs.bind_iff.mp send₁
  obtain ⟨reply, beforeCheck, hrecv, checkRetry⟩ := Runs.bind_iff.mp getReply
  obtain ⟨retry, after, hretry, branch⟩ := Runs.bind_iff.mp checkRetry
  obtain rfl := Runs.perform_iff.mp sent₁
  obtain ⟨hr₁,rfl⟩ := Runs.receive_iff.mp hrecv
  obtain ⟨recognized,rfl⟩ := Runs.lift_iff.mp hretry
  obtain ⟨first,tag₁,rfl⟩ := first_offer hb
  cases retry
  case' some choice =>
    obtain ⟨_,_,ccs,build⟩ := Runs.bind_iff.mp branch
    obtain ⟨⟨effective,bs₂⟩,_,built,send₂⟩ := Runs.bind_iff.mp build
    obtain ⟨_,_,sent₂,recv⟩ := Runs.bind_iff.mp send₂
    obtain ⟨final,rest,hrecv₂,pair⟩ := Runs.bind_iff.mp recv
    obtain rfl := Runs.perform_iff.mp ccs
    obtain rfl := Runs.perform_iff.mp sent₂
    obtain ⟨hr,rfl⟩ := Runs.receive_iff.mp hrecv₂
    obtain ⟨second,tag₂,rfl⟩ := second_offer built
    have begins : Begins cfg t effective final rest := by
      refine ⟨first,some (reply,second),tag₁,?_,?_⟩
      · intro r m eq
        cases eq
        exact ⟨List.mem_singleton.mp hr₁,tag₂⟩
      · intro ee req cert cv fin
        exact ⟨hello,_,hb,choice,_,rfl,recognized,built⟩
    have shStart := begins.suffix
  case' none =>
    have begins : Begins cfg t hello reply beforeCheck := by
      refine ⟨first,none,tag₁,?_,?_⟩
      · intro r m eq
        cases eq
      · intro ee req cert cv fin
        exact ⟨hello,_,hb,rfl,recognized,rfl⟩
    have shStart := begins.suffix
    have hr := hr₁
    have pair := branch
  all_goals
    obtain ⟨_, _, hp, readHello⟩ := Runs.bind_iff.mp pair
    obtain ⟨rfl, rfl⟩ := Runs.pure_iff.mp hp
    obtain ⟨initial, _, hi, putKeys⟩ := Runs.bind_iff.mp readHello
    obtain ⟨_, _, rfl⟩ := hi.initial_session
    obtain ⟨_, _, hread, getEE⟩ := Runs.bind_iff.mp putKeys
    obtain rfl := Runs.perform_iff.mp hread
    obtain ⟨ee, _, heeRun, readEE⟩ := Runs.bind_iff.mp getEE
    obtain ⟨hee, rfl⟩ := Runs.receive_iff.mp heeRun
    obtain ⟨_, _, hextRun, getMsg⟩ := Runs.bind_iff.mp readEE
    obtain ⟨hext, rfl⟩ := Runs.lift_iff.mp hextRun
    obtain rfl := extensions_recorded hext
    -- The next input can be CertificateRequest or Certificate. Preserve every message
    -- between the ServerHello and the actual Certificate used in the checks.
    obtain ⟨msg, afterMsg, hmsg, chooseCert⟩ := Runs.bind_iff.mp getMsg
    obtain ⟨ht, rfl⟩ := Runs.receive_iff.mp hmsg
    dsimp only at chooseCert
    split at chooseCert
    case' isTrue hreq =>
      obtain ⟨_, _, hctxRun, readCert⟩ := Runs.bind_iff.mp chooseCert
      obtain ⟨hctx, rfl⟩ := Runs.lift_iff.mp hctxRun
      obtain ⟨ctx, rfl⟩ := request_recorded hctx
      obtain ⟨cert, cut, hr', toCheck⟩ := Runs.bind_iff.mp readCert
      obtain ⟨ht', rfl⟩ := Runs.receive_iff.mp hr'
      have tag : cert.msg_type = HandshakeType.certificate := List.mem_singleton.mp ht'
      have start := post_requested ctx shStart hi (List.mem_singleton.mp hr)
        (List.mem_singleton.mp hee) (beq_iff_eq.mp hreq) hext hctx
      have negotiatedTrace := negotiated (initial := initial) (ee := ee)
        (req := some msg) (xs := .incoming cert :: cut)
        (s := { (initial.record ee).record msg with certificateRequest := some ctx })
        begins (List.mem_singleton.mp hr) (List.mem_singleton.mp hee)
        (by intro m eq; cases eq; exact beq_iff_eq.mp hreq) hi hext hctx
    case' isFalse hne =>
      have tag : msg.msg_type = HandshakeType.certificate := by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at ht
        exact ht.resolve_left (fun e => hne (beq_iff_eq.mpr e))
      have start := post_direct shStart hi (List.mem_singleton.mp hr)
        (List.mem_singleton.mp hee) hext
      have negotiatedTrace := negotiated (initial := initial) (ee := ee)
        (req := none) (xs := .incoming msg :: afterMsg) (s := initial.record ee)
        begins (List.mem_singleton.mp hr) (List.mem_singleton.mp hee)
        (by intro m eq; cases eq) hi hext rfl
      have toCheck := chooseCert
  all_goals
    -- Retain the same clock, leaf key and updated sessions across all three checks.
    obtain ⟨_, _, hpair, clockRun⟩ := Runs.bind_iff.mp toCheck
    obtain ⟨rfl, rfl⟩ := Runs.pure_iff.mp hpair
    obtain ⟨now, certStart, hn, certRun⟩ := Runs.bind_iff.mp clockRun
    obtain rfl := Runs.perform_iff.mp hn
    obtain ⟨⟨certified, key⟩, _, hc, readCV⟩ := Runs.bind_iff.mp certRun
    obtain ⟨rfl, path⟩ := certificate_binding hc
    obtain ⟨cv, sigStart, hcv, cvRun⟩ := Runs.bind_iff.mp readCV
    obtain ⟨cvTag, rfl⟩ := Runs.receive_iff.mp hcv
    obtain ⟨signedSession, _, hv, readFin⟩ := Runs.bind_iff.mp cvRun
    obtain rfl := hv.signature_checked.1
    obtain ⟨fin, _, hfin, boundRun⟩ := Runs.bind_iff.mp readFin
    obtain ⟨finTag, rfl⟩ := Runs.receive_iff.mp hfin
    obtain ⟨_, _, hb, finRun⟩ := Runs.bind_iff.mp boundRun
    obtain ⟨boundary, rfl⟩ := hb.boundary
    obtain ⟨completed, _, hf, clientRun⟩ := Runs.bind_iff.mp finRun
    obtain ⟨ef, rfl⟩ := Runs.lift_iff.mp hf
    obtain ⟨mac, eq⟩ := finished_iff.mp ef
    cases req : completed.certificateRequest <;> simp only [req] at clientRun
    case' some =>
      obtain ⟨_, _, he, toSend⟩ := Runs.bind_iff.mp clientRun
      obtain ⟨_, rfl⟩ := orInternal_ok he
    case' none => have toSend := clientRun
  all_goals
    -- The only remaining actions are the final flight and application key installation.
    obtain ⟨_, _, hcert, makeFin⟩ := Runs.bind_iff.mp toSend
    obtain ⟨rfl, rfl⟩ := Runs.pure_iff.mp hcert
    obtain ⟨_, _, he', sendCCS⟩ := Runs.bind_iff.mp makeFin
    obtain ⟨encoded, rfl⟩ := orInternal_ok he'
    obtain ⟨_, _, hccs, writeKeys⟩ := Runs.bind_iff.mp sendCCS
    obtain rfl := Runs.perform_iff.mp hccs
    obtain ⟨_, _, hkeys, sendFlight⟩ := Runs.bind_iff.mp writeKeys
    obtain rfl := Runs.perform_iff.mp hkeys
    obtain ⟨_, _, hsend, setKeys⟩ := Runs.bind_iff.mp sendFlight
    obtain rfl := Runs.perform_iff.mp hsend
    obtain ⟨_, _, hread, hwrite⟩ := Runs.bind_iff.mp setKeys
    obtain rfl := Runs.perform_iff.mp hread
    obtain rfl := Runs.perform_iff.mp hwrite
    subst completed
    exact ⟨⟨_, _, cv, fin, key, now⟩, pack ⟨tag, List.mem_singleton.mp cvTag,
      List.mem_singleton.mp finTag, boundary, mac, certStart, sigStart, _, _, encoded,
      ⟨start,negotiatedTrace⟩, path, hv⟩⟩


/-- Every terminating successful trace admits deterministic extraction. -/
public theorem handshake_extracted (h : Runs (handshake cfg) t () []) :
    ∃ (b : Wire) (w : Flight), extractFlight t = some (b,w) ∧ b.Valid ∧ b.Records t ∧
      b.certificate = w.certificate ∧ b.signature = w.signature ∧ b.finished = w.finished ∧
      w.CheckedAt cfg (fun xs => PostHello w.before t xs ∧ b.Negotiated cfg t w.before xs) := by
  obtain ⟨w,b,valid,wire,cert,sig,fin,body⟩ := handshake_trace h
  exact ⟨b,w,extractFlight_eq wire body cert sig fin,valid,wire,cert,sig,fin,body⟩

end TlsAuthentication.Targets.Recorder
