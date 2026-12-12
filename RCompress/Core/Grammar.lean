import RCompress.Core.FieldVector
import RCompress.Formats.Alphabet

/-!
A grammar carries a relation on finite words, an executable cursor and
a proof that every accepted word consumes exactly that prefix. The
relation composes by existential splitting, independently of cursor
execution. Empty productions are allowed. Recursive clients must supply
a separate termination argument.
-/
namespace RCompress.Wire

structure Grammar (α : Type) where
  accepts : α → Bits → Prop
  run : Reader α
  correct : Exact run accepts

namespace Grammar
variable {α β : Type}

def production (x : α) : Grammar α where
  accepts y bits := x = y ∧ bits = []
  run bs := some (x,bs)
  correct := by
    intro bs y tail
    simp [and_assoc]

def follow (g : Grammar α) (f : α → Grammar β) : Grammar β where
  accepts y bits :=
    ∃ x a b, g.accepts x a ∧ (f x).accepts y b ∧ bits = a ++ b
  run bs := do
    let (x,r) ← g.run bs
    (f x).run r
  correct := by
    intro bs y tail
    constructor
    · intro got
      obtain ⟨⟨x,r⟩,one,two⟩ := Option.bind_eq_some_iff.mp got
      obtain ⟨a,h,rfl⟩ := (g.correct ..).mp one
      obtain ⟨b,s,rfl⟩ := ((f x).correct ..).mp two
      exact ⟨_,⟨x,a,b,h,s,rfl⟩,(List.append_assoc ..).symm⟩
    · rintro ⟨_,⟨x,a,b,h,s,rfl⟩,rfl⟩
      rw [List.append_assoc]
      exact Option.bind_eq_some_iff.mpr
        ⟨(x,b ++ tail),(g.correct ..).mpr ⟨_,h,rfl⟩,((f x).correct ..).mpr ⟨_,s,rfl⟩⟩

instance : Monad Grammar where
  pure := production
  bind := follow

def reject : Grammar α where
  accepts _ _ := False
  run _ := none
  correct := by intro bs x r; simp

def guardP (p : Prop) [Decidable p] : Grammar Unit :=
  if p then pure () else reject

def requireSome (x : Option α) : Grammar α :=
  match x with
  | some y => pure y
  | none => reject

def field (n : Nat) : Grammar Nat := ⟨Field n,readLow n,readLow_exact n⟩

def fields (w n : Nat) : Grammar (List Nat) where
  accepts xs bs := xs.length = n ∧ Fields w xs bs
  run := readFields w n
  correct := by
    intro bs x r
    rw [readFields_iff]
    simp only [fields_shape]
    grind

def code (a : Alphabet) : Grammar Nat := ⟨a.shape,a.parse,a.reading⟩

def bit : Grammar Bool where
  accepts val bs := bs = [val]
  run bs := match bs with
    | [] => none
    | v :: rest => some (v,rest)
  correct := by
    intro bs val rest
    cases bs <;> simp

def take (n : Nat) : Grammar Bits where
  accepts front bs := front.length = n ∧ bs = front
  run bs := if (bs.take n).length = n then some (bs.take n,bs.drop n) else none
  correct := by
    intro bs front rest
    constructor
    · intro e
      dsimp only at e
      split at e
      next size => cases e; exact ⟨_,⟨size,rfl⟩,(List.take_append_drop ..).symm⟩
      next => contradiction
    · rintro ⟨_,⟨rfl,rfl⟩,rfl⟩
      simp

def many (g : Grammar α) : Nat → Grammar (List α)
  | 0 => pure []
  | n+1 => do
    let x ← g
    let xs ← many g n
    return x :: xs

theorem run_iff (g : Grammar α) (bs : Bits) (x : α) (tail : Bits) :
    g.run bs = some (x,tail) ↔ ∃ front, g.accepts x front ∧ bs = front ++ tail :=
  g.correct ..

theorem run_append (g : Grammar α) {xs : Bits} {x : α} (ok : g.accepts x xs) (rest : Bits) :
    g.run (xs ++ rest) = some (x,rest) :=
  (g.correct ..).mpr ⟨_,ok,rfl⟩

theorem unique (g : Grammar α) {a b p q : Bits} {x y : α}
    (one : g.accepts x a) (two : g.accepts y b) (eq : a ++ p = b ++ q) :
    x = y ∧ p = q := by
  have e := g.run_append one p
  rw [eq,g.run_append two] at e
  exact Prod.mk.inj (Option.some.inj e.symm)

@[simp] theorem run_pure (x : α) (bs : Bits) :
    (pure x : Grammar α).run bs = some (x,bs) := rfl

@[simp] theorem run_bind (g : Grammar α) (f : α → Grammar β) (bs : Bits) :
    (g >>= f).run bs = (g.run bs).bind (fun (x,r) => (f x).run r) := rfl

@[simp] theorem run_field (w : Nat) (bs : Bits) : (field w).run bs = readLow w bs := rfl

@[simp] theorem run_bit (b : Bool) (bs : Bits) : bit.run (b :: bs) = some (b,bs) := rfl

@[simp] theorem run_reject (bs : Bits) : (reject : Grammar α).run bs = none := rfl

theorem consumed {g : Grammar α} {x : α} {bs rest : Bits}
    (ok : g.run bs = some (x,rest)) : rest.length ≤ bs.length := by
  obtain ⟨front,_,rfl⟩ := (g.correct ..).mp ok
  simp

end Grammar
end RCompress.Wire
