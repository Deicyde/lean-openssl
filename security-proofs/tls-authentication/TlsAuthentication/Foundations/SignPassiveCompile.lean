module

public import TlsAuthentication.Foundations.SignPassiveDecode

/-!
# Synthesize the next network control and index after a passive prefix

One Boolean expression is compiled per requested register. The construction
is independent of enrollment, host, key material and hidden state. Repeated
subexpressions may cost work, so this functional proof does not assert
a uniform size bound.
-/

namespace TlsAuthentication.Foundations.Signatures.Order.Passive
open Targets Circuit Source Authority Authority.Lookup

namespace Signal

@[expose] public def walk : Program → List Signal → (List Signal → Signal) → Signal
  | [], past, finish => finish past
  | r :: rs, past, finish =>
    decode r (regs past r) fun reply => walk rs (past ++ reply.map bit) finish

public theorem walk_ok (input : Bits) (rs : Program) (past : List Signal)
    (finish : List Signal → Signal) (result : Bits → Bool)
    (h : ∀ xs, eval input (finish xs) = result (xs.map (eval input))) :
    eval input (walk rs past finish) = result (compute rs (past.map (eval input))) := by
  induction rs generalizing past with
  | nil => exact h _
  | cons r rs ih =>
    rw [walk,decode_ok,ih,List.map_append,List.map_map]
    simp only [Function.comp_def,eval_bit,compute]
    rw [show (fun b : Bool => b) = id from rfl,List.map_id]

@[expose] public def pub (width : Nat) :=
  (List.range width).map fun i => Signal.source (i+2)

public theorem pub_ok (input : Bits) (width : Nat) (room : width ≤ input.length) :
    (pub width).map (eval input) = input.take width := by
  apply List.ext_getElem
  · simp only [pub,List.length_map,List.length_range,List.length_take,Nat.min_eq_left room]
  intro j hj hk
  simp only [pub,List.getElem_map,List.getElem_range,eval,List.getElem_take]
  change wire input j = _
  rw [wire,List.getElem?_eq_getElem (by rw [List.length_take] at hk; omega)]
  rfl

@[expose] public def column (width : Nat) (rs : Program) (r : Round) (j : Nat) :=
  walk rs (pub width) fun past => get (regs past r) j

public theorem column_ok (width : Nat) (rs : Program) (r : Round) (j : Nat)
    (input : Bits) (room : width ≤ input.length) :
    eval input (column width rs r j) =
      wire (gates (compute rs (input.take width)) r.code) j := by
  rw [column,walk_ok (result := fun past => wire (gates past r.code) j)
    (h := fun xs => by rw [eval_get,regs_ok]),pub_ok _ _ room]

@[expose] public def bundle (signal : Nat → Signal) : List Nat → Code
  | [] => []
  | i :: is =>
    let later := bundle signal is
    later ++ emit later.length (signal i)

@[expose] public def address (signal : Nat → Signal) : List Nat → Nat → Nat
  | [], _ => 0
  | i :: is, j => if i = j then 0 else
    (emit (bundle signal is).length (signal i)).length + address signal is j

public theorem bundle_ok (input : Bits) (signal : Nat → Signal) (is : List Nat)
    (j : Nat) (mem : j ∈ is) :
    wire (gates input (bundle signal is)) (address signal is j) = eval input (signal j) := by
  induction is with
  | nil => contradiction
  | cons i is ih =>
    let later := bundle signal is
    let here := emit later.length (signal i)
    rw [bundle,address]
    change wire (Lookup.run (false :: true :: input) (later ++ here)) _ = _
    rw [run_append]
    split
    · rename_i eq
      subst j
      exact emit_ok _ _ later.length _ (wire_after _ later)
    · rename_i neq
      rw [wire_after]
      exact ih ((List.mem_cons.mp mem).resolve_left (Ne.symm neq))

end Signal

@[expose] public def synth (width : Nat) (rs : Program) (r : Round) : Round :=
  let signal := Signal.column width rs r
  let outputs := r.tag.toList ++ r.argument
  let pin := Signal.address signal outputs
  ⟨Signal.bundle signal outputs,r.tag.map pin,r.argument.map pin,[],[]⟩

public theorem synth_ok (width : Nat) (rs : Program) (r : Round)
    (input : Bits) (room : width ≤ input.length) :
    control (synth width rs r) input = control r (compute rs (input.take width)) ∧
    index (synth width rs r) input = index r (compute rs (input.take width)) := by
  let signal := Signal.column width rs r
  let outputs := r.tag.toList ++ r.argument
  let pin := Signal.address signal outputs
  have read (is : List Nat) (sub : is ⊆ outputs) :
      readNat (gates input (Signal.bundle signal outputs)) (is.map pin) =
        readNat (gates (compute rs (input.take width)) r.code) is := by
    induction is with
    | nil => rfl
    | cons j js ih =>
      have tail := ih (fun _ mem => sub (List.mem_cons_of_mem _ mem))
      have one := (Signal.bundle_ok input signal outputs j (sub List.mem_cons_self)).trans
        (Signal.column_ok width rs r j input room)
      simp only [readNat,List.map_cons,List.foldr_cons] at tail ⊢
      rw [tail,one]
  simp only [Source.control,Source.index,synth,Vector.toList_map]
  exact ⟨read _ (fun _ h => List.mem_append_left _ h),read _ (fun _ h => List.mem_append_right _ h)⟩

end TlsAuthentication.Foundations.Signatures.Order.Passive
