import TlsAuthentication.Witness.SampleRun

/-!
Run with `lake env lean -s 65536 --run CheckAcceptance.lean`.
This executes all four calls without invoking the certificate checker.
The negative control withholds the last byte of the final record.
-/

open TlsAuthentication TlsAuthentication.Composition TlsAuthentication.Witness
open TlsAuthentication.Witness.Site Spec.TlsConn

private def observed : Event → String
  | .serverMessage (.serverHello _) => "ServerHello"
  | .serverMessage .encryptedExtensions => "EncryptedExtensions"
  | .serverMessage (.certificate [_]) => "Certificate"
  | .serverMessage (.certificateVerify _) => "CertificateVerify"
  | .serverMessage .finished => "Finished"
  | _ => "unexpected event"

private def runCalls (collision truncate : Bool) : IO Unit := do
  let ω := SampleRun.sample collision
  let host := gridHost epoch ω.2
  let i := spec #v[127,0,0,1]
  let .done st := (i.setup (profile SampleRun.ca ω.1.1).cfg).run.run (host 0)
    | throw <| IO.userError "setup failed"
  let .done (mid,.ret (-1)) := stepAt i host 0 st .connect
    | throw <| IO.userError "unexpected first connect"
  let .done (empty,.retBytes n xs) := stepAt i host 1 mid (.bioRead 65535)
    | throw <| IO.userError "BIO read failed"
  let reply := (server SampleRun.ca SampleRun.peer).receive (initial ω.1) 0 xs
  let ys := if truncate then reply.2.1.dropLast else reply.2.1
  let .done (fed,.ret wrote) := stepAt i host 2 empty (.bioWrite ys)
    | throw <| IO.userError "BIO write failed"
  let .done (last,.ret ret) := stepAt i host 3 fed .connect
    | throw <| IO.userError "second connect did not return"
  let events := last.events.map observed
  let branch := if collision then "backup CA" else "primary CA"
  IO.println s!"{branch}, read {n}, wrote {wrote}, connect {ret}, done {last.handshakeDone}, {events}"
  let prefixEvents := ["ServerHello", "EncryptedExtensions", "Certificate", "CertificateVerify"]
  unless n == 191 && xs.length == 191 && reply.2.1.length == 616 && wrote == (ys.length : Int) do
    throw <| IO.userError "unexpected record length"
  if truncate then
    unless ret == -1 && !last.handshakeDone && events == prefixEvents &&
        last.transport.input.length == 57 && last.transport.output.isEmpty do
      throw <| IO.userError "unexpected response to a truncated flight"
  else
    unless ret == 1 && last.handshakeDone && events == prefixEvents ++ ["Finished"] &&
        last.transport.input.isEmpty && last.transport.output.length == 64 do
      throw <| IO.userError "unexpected response to a complete flight"

def main : IO Unit := do
  for collision in [false,true] do
    runCalls collision false
    runCalls collision true
