module

public import TlsAuthentication.Foundations.SignPassiveGrowth

/-!
# Numeric regression for an adaptive passive prefix

The program can feed zero to three bytes, drain a length selected from
earlier reply bits, inspect an error, request disclosure by an eight-bit
index, then try to connect. The first four instructions use the passive
compiler. This is a cost calculation, with no claim of client acceptance.
-/

namespace TlsAuthentication.Foundations.Signatures.Order.Passive.Cost.Example
open Targets Circuit

@[expose] public def write : Round :=
  ⟨[],#v[0,1,0],[],[2,4],
    [#v[2,3,4,5,6,7,8,9],#v[10,11,12,13,14,15,16,17],#v[18,19,20,21,22,23,24,25]]⟩

@[expose] public def drain : Round := ⟨[],#v[1,1,0],[4103,4104,4105],[],[]⟩
@[expose] public def check : Round := ⟨[],#v[0,0,1],[4106,4107],[],[]⟩
@[expose] public def reveal : Round :=
  ⟨[],#v[0,1,1],[2,3,4,4103,4104,4110,4111,4112],[],[]⟩
@[expose] public def connect : Round := ⟨[],#v[1,0,0],[],[],[]⟩
@[expose] public def network : Program := [write,drain,check,reveal,connect]

public theorem valid : Circuit.Eligible Calibration.network network := by
  unfold Circuit.Eligible
  constructor <;> decide +kernel

public theorem counts :
    gateCount [] write = 6 ∧
    gateCount [write] drain = 876 ∧
    gateCount [write,drain] check = 21790 ∧
    gateCount [write,drain,check] reveal = 408298 := by
  decide +kernel

public theorem bits :
    charge Calibration.resources 4096 [] write +
    charge Calibration.resources 4096 [write] drain +
    charge Calibration.resources 4096 [write,drain] check +
    charge Calibration.resources 4096 [write,drain,check] reveal = 33247113 := by
  decide +kernel

public theorem fits :
    bill Calibration.resources network 4096 (fun i => i < 4) ≤ 8*Calibration.resources.work := by
  decide +kernel

end TlsAuthentication.Foundations.Signatures.Order.Passive.Cost.Example
