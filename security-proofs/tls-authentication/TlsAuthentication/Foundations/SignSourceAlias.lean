module

public import TlsAuthentication.Foundations.SignOnlineLast
import all TlsAuthentication.Foundations.SignatureTrace

/-!
# Directory aliases in actual signing games

The network uses the handle it read. The canonical simulation uses an
arbitrary handle for the same key. Both the state (including counters)
and the reply agree even when these handles differ. The two payloads
are irrelevant on disclosure and idle calls.
-/

namespace TlsAuthentication.Foundations.Signatures.Order.Source
open Targets Targets.Recorder Circuit Composition Experiment

variable {S : Type} {p : PublicInput} {m n : Oracle.Move}
  {srv : Server S} {s : S} {h : History} {coins : Nat → Bytes}
  {slots i j : Nat} {reply : Bits}

@[expose] public def keyAt (p : PublicInput) (i : Nat) : Option Key :=
  p.directory[i]?.map Grant.key

public theorem keyAt_eq {k : Key} {i : Nat} :
    keyAt p i = some k ↔ HasKey p k i := by
  unfold keyAt HasKey
  exact Option.map_eq_some_iff

public theorem keyAt_handle {g : Grant} (found : p.directory[i]? = some g) :
    keyAt p i = keyAt p (handle p g.key) :=
  (keyAt_eq.mpr ⟨g,found,rfl⟩).trans
    (keyAt_eq.mpr (handle_ok ⟨g,List.mem_of_getElem? found,rfl⟩)).symm

/-- Exactly the fields used by a query, allowing directory aliases. -/
@[expose] public def Same (p : PublicInput) (m n : Oracle.Move) : Prop :=
  m.tag = n.tag ∧ (n.tag = 7 ∨
    keyAt p m.index = keyAt p n.index ∧ (n.tag = 6 ∨ m.left = n.left))

public theorem Same.refl (p : PublicInput) (m : Oracle.Move) : Same p m m :=
  ⟨rfl,.inr ⟨rfl,.inr rfl⟩⟩

public theorem Same.idle {p : PublicInput} (tag : m.tag = 7) : Same p m Order.idle :=
  ⟨tag,.inl rfl⟩

public theorem Same.query (same : Same p m n) (srv : Server S) (s : S)
    (coins : Nat → Bytes) (slots : Nat) (st : State) :
    Signatures.query srv s p coins slots st m = Signatures.query srv s p coins slots st n := by
  obtain ⟨tag,skip | ⟨dir,left⟩⟩ := same
  · rw [skip_query (tag.trans skip),skip_query skip]
  unfold keyAt at dir
  unfold Signatures.query
  cases a : p.directory[m.index]? <;> cases b : p.directory[n.index]? <;>
    simp only [a,b,Option.map_none,Option.map_some] at dir
  · rfl
  · contradiction
  · contradiction
  have key := Option.some.inj dir
  rcases left with reveal | msg
  · simp [key,tag,reveal]
  · simp [key,tag,msg]

public theorem Same.answer (same : Same p m n)
    (ok : Answer srv s p h coins slots i n j reply) :
    Answer srv s p h coins slots i m j reply := by
  cases ok with
  | idle skip => exact .idle (same.1.trans skip)
  | failed k failed =>
    exact .failed _ (fun st count => (same.query _ _ _ _ _).trans (failed st count))
  | reveal g sk found cred tag logged =>
    have dir := (same.2.resolve_left (by omega)).1
    obtain ⟨other,look,key⟩ := keyAt_eq.mp
      (dir.trans (keyAt_eq.mpr ⟨g,found,rfl⟩))
    exact .reveal other sk look (key.symm ▸ cred) (same.1.trans tag) (key.symm ▸ logged)
  | sign g op found key alg msg logged within tape =>
    have not7 : n.tag ≠ 7 := by intro eq; rw [eq] at alg; cases alg
    have not6 : n.tag ≠ 6 := by intro eq; rw [eq] at alg; cases alg
    obtain ⟨dir,left⟩ := same.2.resolve_left not7
    obtain ⟨other,look,eq⟩ := keyAt_eq.mp
      (dir.trans (keyAt_eq.mpr ⟨g,found,key⟩))
    exact .sign other op look eq (by rwa [same.1]) ((left.resolve_left not6).trans msg)
      logged within tape

public theorem copies_alias {w : Flight} (copy : Copies p w n)
    (tag : m.tag = n.tag) (dir : keyAt p m.index = keyAt p n.index)
    (left : m.left = n.left) (right : m.right = n.right) : Copies p w m := by
  refine ⟨keyAt_eq.mp (dir.trans (keyAt_eq.mpr copy.1)),left.trans copy.2.1,?_⟩
  intro cv parsed
  obtain ⟨alg,sig⟩ := copy.2.2 cv parsed
  exact ⟨tag.trans alg,right.trans sig⟩

public theorem disclose_same {g : Grant} {secret : Option Bytes}
    (found : p.directory[i]? = some g) (tag : m.tag = 6) (idx : m.index = i) :
    Same p m (disclose p g.key secret).1 := by
  have has : ∃ d ∈ p.directory, d.key = g.key := ⟨g,List.mem_of_getElem? found,rfl⟩
  simp only [disclose,ite_eq_left has]
  exact ⟨tag,.inr ⟨idx ▸ keyAt_handle found,.inl rfl⟩⟩

end TlsAuthentication.Foundations.Signatures.Order.Source
