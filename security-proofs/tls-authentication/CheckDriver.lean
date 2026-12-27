import TlsAuthentication.Witness.AllInputs
import Lean.Elab.Command
import Lean.Util.CollectAxioms
import TlsAuthentication.Witness.ConcreteAcceptance

/-!
Check the optional concrete calculations and their consequences with
`lake env lean CheckDriver.lean`. The default build checks the generic driver.
-/
open TlsAuthentication

run_cmd do
  for name in [
      ``Witness.Site.SampleRun.server_bytes,
      ``Witness.Site.SampleRun.exchange_nonzero,
      ``Witness.Site.SampleRun.backupKeysDiffer,
      ``Witness.Site.SampleRun.ordinaryKeysDiffer,
      ``Witness.Site.SampleRun.derive_apart,
      ``Witness.Site.SampleRun.setup_draws,
      ``Witness.Site.SampleRun.draw_cookie1,
      ``Witness.Site.SampleRun.draw_cookie2,
      ``Witness.Site.SampleRun.draw_cookie3,
      ``Witness.Site.SampleRun.draw_rand,
      ``Witness.Site.SampleRun.draw_sid,
      ``Witness.Site.SampleRun.draw_priv,
      ``Witness.Site.SampleRun.draw_ticket,
      ``Witness.Site.SampleRun.executed,
      ``Witness.Site.SampleRun.computed,
      ``Witness.Site.SampleRun.accepts,
      ``Witness.Site.SampleRun.connected,
      ``Witness.Site.SampleRun.client_steps,
      ``Witness.Site.SampleRun.all_client_steps,
      ``Witness.Site.SampleRun.all_ordinary,
      ``Witness.Site.SampleRun.live,
      ``Witness.Site.SampleRun.exact_delivery,
      ``Witness.Site.SampleRun.exact_implementation_delivery,
      ``Witness.Site.SampleRun.shared_branches,
      ``Witness.Site.SampleRun.instance_iff,
      ``Witness.Site.SampleRun.realizable,
      ``Witness.Site.SampleRun.complete_of_work,
      ``Witness.Site.SampleRun.positive_probability] do
    let axioms ← Lean.collectAxioms name
    for ax in axioms do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unexpected axiom {ax} in {name}"

open TlsAuthentication.Witness.Site
#print axioms Driver.executes
#print axioms SampleRun.executed
#print axioms SampleRun.computed
#print axioms SampleRun.connected
#print axioms SampleRun.client_steps
#print axioms SampleRun.positive_probability
#print axioms SampleRun.all_ordinary
#print axioms SampleRun.live
#print axioms SampleRun.exact_delivery
#print axioms SampleRun.exact_implementation_delivery
#print axioms SampleRun.shared_branches
#print axioms SampleRun.instance_iff
#print axioms SampleRun.realizable
#print axioms SampleRun.complete_of_work
