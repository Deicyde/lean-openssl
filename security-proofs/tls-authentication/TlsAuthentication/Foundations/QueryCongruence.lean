module

public import TlsAuthentication.Foundations.SignatureBound
public import TlsAuthentication.Foundations.SampledAuthority

/-!
# What the signing challenger can observe

The signing game reads the long-term credential map and at most the
in-range signing tapes. No equality of the server's full state is needed.
-/

namespace TlsAuthentication.Foundations.Signatures
open Targets Composition Experiment

variable {Ω S : Type} {d : Deployment Ω S} {plan : ServicePlan S}
  {en : Enrollment Ω} {q : Resources} {r : Recorder} {e : Advantages}

public theorem query_congr (srv : Server S) (p : PublicInput) {s s' : S}
    (cred : srv.credential s = srv.credential s') {coins coins' : Nat → Bytes} {n : Nat}
    (same : ∀ i, i < n → coins i = coins' i) :
    query srv s p coins n = query srv s' p coins' n := by
  funext st m
  by_cases out : n ≤ st.count
  · simp only [query, cred, out, ↓reduceIte]
  · simp only [query, cred, same st.count (Nat.lt_of_not_ge out)]

public theorem win_congr (h : Registered d en) {u v : Ω}
    (hu : d.law.support u) (hv : d.law.support v)
    (seed : en.seed u = en.seed v)
    (same : ∀ i, i < plan.slots →
      plan.signCoins (d.initial u) i = plan.signCoins (d.initial v) i)
    (player : Oracle.Player) :
    Win d.server (d.initial u) (d.publicInput u) (plan.signCoins (d.initial u)) plan.slots player ↔
    Win d.server (d.initial v) (d.publicInput v) (plan.signCoins (d.initial v)) plan.slots player := by
  obtain ⟨pub, _, keys⟩ := h.agree hu hv seed
  unfold Win
  rw [pub, query_congr _ _ keys same]

end TlsAuthentication.Foundations.Signatures
