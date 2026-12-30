module

public import TlsAuthentication.Foundations.SignPassiveMass

/-!
# Exact costs for every branch of the passive API decoder

A count field makes two copies of the continuation per bit. Compute
that cost by doubling a single integer, then combine the eight possible
control tags. The cost depends only on syntax, including register reuse.
-/

namespace TlsAuthentication.Foundations.Signatures.Order.Passive.Cost
open Targets Circuit Signal

variable {w : Nat} {xs : List Signal} {p : Nat → Nat}

@[expose] public def counter (p : Nat → Nat) : List Nat → Nat → Nat
  | [], n => n
  | i :: is, n => counter p is (mux (p i) n n)

@[expose] public def test (p : Nat → Nat) : List Nat → Nat
  | [] => 2
  | i :: is => mux (p i) 2 (test p is)

private theorem counter_rated (ok : ∀ i, Rated w (get xs i) (p i))
    (is : List Nat) (k : Nat → Signal) (n : Nat) (tail : ∀ j, Rated w (k j) n) :
    Rated w (branch xs is k) (counter p is n) := by
  induction is generalizing k n with
  | nil => exact tail _
  | cons i is ih =>
    rw [branch,counter]
    exact ih _ _ (fun j => (ok i).choose (tail _) (tail _))

private theorem test_rated (ok : ∀ i, Rated w (get xs i) (p i)) (is : List Nat) :
    Rated w (nonzero xs is) (test p is) ∧ Rated w (positive xs is) (test p is) := by
  induction is with
  | nil => exact ⟨leaf _ _,leaf _ _⟩
  | cons i is ih =>
    exact ⟨(ok i).choose (leaf _ _) ih.1,(ok i).choose (leaf _ _) ih.1⟩

@[expose] public def tags (p : Nat → Nat) : List Nat → (Nat → Nat) → Nat
  | [], f => f 0
  | i :: is, f => tags p is (fun j => mux (p i) (f (2*j+1)) (f (2*j)))

private theorem tags_rated (ok : ∀ i, Rated w (get xs i) (p i))
    (is : List Nat) (k : Nat → Signal) (f : Nat → Nat)
    (tail : ∀ j, Rated w (k j) (f j)) :
    Rated w (branch xs is k) (tags p is f) := by
  induction is generalizing k f with
  | nil => exact tail _
  | cons i is ih =>
    rw [branch,tags]
    exact ih _ _ (fun j => (ok i).choose (tail _) (tail _))

@[expose] public def price (r : Round) (n : Nat) : Nat :=
  let costs := runCost [] r.code
  let p := atWire costs
  tags p r.tag.toList fun t =>
    match t with
    | 2 => counter p r.count n
    | 3 => mux (test p r.argument) n n
    | 4 => mux (test p r.argument) n n
    | _ => n

public theorem decode_rated {past : List Signal} (leaves : Leaves w past)
    (r : Round) (k : Bits → Signal) (n : Nat) (tail : ∀ bs, Rated w (k bs) n) :
    Rated w (decode r (regs past r) k) (price r n) := by
  have ok := register_rated leaves r
  have flags := test_rated ok r.argument
  unfold decode price
  dsimp only
  apply tags_rated ok
  intro j
  match j with
  | 0 | 1 | _+5 => exact tail _
  | 2 => exact counter_rated ok r.count _ n (fun _ => tail _)
  | 3 => exact flags.1.choose (tail _) (tail _)
  | 4 => exact flags.2.choose (tail _) (tail _)

@[expose] public def columns (rs : Program) (r : Round) (j : Nat) : Nat :=
  rs.foldr price (register r j)

private theorem walk_rated (rs : Program) (r : Round) (j : Nat)
    (past : List Signal) (leaves : Leaves w past) :
    Rated w (walk rs past (fun ps => get (regs ps r) j)) (columns rs r j) := by
  induction rs generalizing past with
  | nil => exact register_rated leaves r j
  | cons u rs ih =>
    change Rated w (walk (u :: rs) past _) (price u (columns rs r j))
    rw [walk]
    exact decode_rated leaves u _ _ (fun bs => ih _ (leaves.append bs))

public theorem column_rated (w : Nat) (rs : Program) (r : Round) (j : Nat) :
    Rated w (column w rs r j) (columns rs r j) :=
  walk_rated rs r j (pub w) (start w)

@[expose] public def gateCount (rs : Program) (r : Round) : Nat :=
  ((r.tag.toList ++ r.argument).map (columns rs r)).sum

end TlsAuthentication.Foundations.Signatures.Order.Passive.Cost
