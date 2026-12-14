import RCompress.Formats.Brotli.ModeTransfer
import RCompress.Formats.Brotli.Instruction

namespace RCompress.Brotli.Bridge
open Wire

theorem on_success {α β : Type} {h j : Grammar α} {f g : α → Grammar β}
    (head : h = j) (same : ∀ x xs r, h.run xs = some (x,r) → f x = g x) :
    (h >>= f) = (j >>= g) := by
  subst j
  apply Bounded.sameGrammar
  intro xs
  rw [Grammar.run_bind,Grammar.run_bind]
  cases read : h.run xs with
  | none => rfl
  | some pair =>
    obtain ⟨x,r⟩ := pair
    simp only [Option.bind_some,same _ _ _ read]

namespace Transfer

variable {p : Transfer} {b : Bool} {c : Code} {i n : Nat}

theorem selected (ok : p.Sound) (hit : (p.coder b).distance i n = some c) :
    c.Limited (p.base.layout.count false) := by
  unfold Coding.distance at hit
  obtain ⟨_,_,found⟩ := Option.bind_eq_some_iff.mp hit
  simp only [coder,Control.build,List.getElem?_toArray] at found
  exact ok.2.2.2.2 _ (List.mem_of_getElem? found)

theorem literals_eq (p : Transfer) (a b : Bool) (t : ContextTables) (s : Category)
    (x y : UInt8) (rev : Bytes) (n : Nat) :
    literals t (p.coder a) s x y rev n = literals t (p.coder b) s x y rev n := by
  induction n generalizing s x y rev with
  | zero => rfl
  | succ n ih =>
    simp only [literals,ih]
    rfl

theorem reference_eq (ok : p.Sound) (a b : Bool) (t : ContextTables) (d : Category)
    (recent : Recent) (q : Command) (ins : Inserted) :
    reference t (p.coder a) d recent q ins = reference t (p.coder b) d recent q ins := by
  simp only [reference,feed]
  split
  · have lt : 0 < p.base.layout.count false := Nat.lt_of_lt_of_le
      (by decide : 0 < 64) (Layout.grid ok.1).1
    have eq : (p.coder a).params.distance recent 0 = (p.coder b).params.distance recent 0 :=
      Layout.same_distance ok.1 lt recent a b
    rw [eq]
    rfl
  · apply on_success rfl
    intro kind _ _ _
    apply on_success rfl
    intro book _ _ get
    have limit := selected ok (require_iff.mp get).1
    apply on_success rfl
    intro tag _ _ read
    have lt := limit tag (Code.exact.mp read).1
    have eq : (p.coder a).params.distance recent tag = (p.coder b).params.distance recent tag :=
      Layout.same_distance ok.1 lt recent a b
    rw [eq]
    rfl

/-- Unchanged command bits suffice for *all* continuations, including
    early ends, category changes and references to recent distances. -/
theorem instruction_eq (ok : p.Sound) (a b : Bool) (t : ContextTables) (s : Categories)
    (recent : Recent) (x y : UInt8) (n : Nat) :
    instruction t (p.coder a) s recent x y n = instruction t (p.coder b) s recent x y n := by
  simp only [instruction,p.literals_eq a b,reference_eq ok a b]
  rfl

end Transfer
end RCompress.Brotli.Bridge
