module

public import TlsAuthentication.Contract
public import TlsAuthentication.Foundations.Origins

/-! # Provenance for the server in the authentication contract -/

namespace TlsAuthentication.Conditional
open Targets Foundations

variable {Ω S : Type} (d : Deployment Ω S) (plan : ServicePlan S)

/-- Single use, the provenance of every completed flight and agreement
of the exchange recomputation with every issued-wire witness. -/
public theorem origins (hServer : HonestServer d.game plan) : d.game.ServerOrigins :=
  hServer.origins

/-- Registration, independent coins and the local server rules suffice
to derive the complete model, including global server history. -/
public theorem Environment.model {en : Enrollment Ω} {q : Resources}
    (env : Environment d plan en q) : Model d :=
  model_of_origins env.registry env.coins env.server (origins d plan env.server)

end TlsAuthentication.Conditional
