module

public import TlsAuthentication.Witness.ClientRun
import all Spec
import all tls.Connection
import all tls.Wire

/-! # Closing the execution checker from the actual call equations -/

namespace TlsAuthentication.Witness.Site.Handshake
open Targets Foundations Composition Experiment Spec.TlsConn Spec.Tlsext
attribute [local irreducible] law key secret credential Spec.TlsConn.setup Spec.TlsConn.step

private theorem final_of_checked {der : Bytes} {peer : ServerSend} {last : Client}
    (h : Checked der peer last) : finalCheck der peer last = true := by
  obtain ⟨_,done,empty,len,⟨hello,leaf,events,derEq⟩,r,w⟩ := h
  simp only [finalCheck, Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨⟨⟨⟨⟨done,empty⟩,len⟩,?_⟩,r⟩,w⟩
  rw [events, messageCheck]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨trivial,derEq⟩

/-- A replay of the actual setup, calls and server transaction proves
the original Boolean result without executing any primitive in a compiler. -/
public theorem check_of_accepted {issue : Issuer} {f : Direct.Front} {ω : Tape}
    (h : Accepted issue f ω) : check issue f ω = true := by
  obtain ⟨st,mid,next,ys,op,peer,last,init,first,size,sent,sid,len,finish,checked⟩ := h
  simp only [check, init, first, sent, finish, Bool.and_eq_true, decide_eq_true_eq]
  exact ⟨⟨⟨size,sid⟩,len⟩,final_of_checked checked⟩

end TlsAuthentication.Witness.Site.Handshake
