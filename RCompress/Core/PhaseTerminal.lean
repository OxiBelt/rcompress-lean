import RCompress.Core.PhaseMap

namespace RCompress.Wire.PhaseMap

/-- A downstream region known only by its final byte count has a
    single parameter. It can be carried backward through any effect. -/
def Effect.prepend : Effect → Nat → Nat
  | .linear n, k => n+k
  | .cut r z, k => r.val+up (z+k)

def Effect.key (f : Effect) := f.prepend 0

variable {x y : Effect} {a b : Nat}

theorem backward (x : Effect) (p k : Nat) :
    octets (x.eval p + k) = octets (p + x.prepend k) := by
  cases x <;> simp only [octets,Effect.eval,Effect.prepend,up] <;> omega

theorem terminal (x : Effect) (p : Nat) :
    octets (x.eval p) = octets (p+x.key) := by
  simpa only [Nat.add_zero,Effect.key] using backward x p 0

theorem distinguish (obs : ∀ p < 8, octets (p+a) = octets (p+b)) : a = b := by
  have x := obs (padding a) (Nat.mod_lt _ (by decide))
  have y := obs (padding b) (Nat.mod_lt _ (by decide))
  unfold padding octets at x y;omega

theorem key_iff : x.key = y.key ↔
    ∀ p < 8, octets (x.eval p) = octets (y.eval p) := by
  simp only [terminal]
  exact ⟨fun h _ _ => by rw [h],distinguish⟩

theorem prepend_compose (x y : Effect) (k : Nat) :
    (thenDo x y).prepend k = x.prepend (y.prepend k) := by
  apply distinguish
  intro p _
  rw [← backward,compose,backward,backward]

theorem plus_up (n : Nat) : n + padding n = up n := by
  unfold padding up;omega

theorem before_align (a z k : Nat) :
    (alignAt a z).prepend k = a + up (z+k) := by
  simp only [alignAt,Effect.prepend,up];omega

theorem before_linear (x k : Nat) : (Effect.linear x).prepend k = x+k := rfl

/-- In a suffix with known byte closing, traversing right-to-left
    uses one scalar. Balanced reduction still needs the richer effect. -/
def push : List Effect → Nat → Nat
  | [], k => k
  | x::xs,k => x.prepend (push xs k)

def fold : List Effect → Effect
  | [] => .linear 0
  | x::xs => thenDo x (fold xs)

theorem push_iff (xs : List Effect) (k : Nat) :
    push xs k = (fold xs).prepend k := by
  induction xs with
  | nil => exact (Nat.zero_add _).symm
  | cons x xs ih => rw [push,fold,prepend_compose,ih]

theorem fold_append (xs ys : List Effect) :
    fold (xs++ys) = thenDo (fold xs) (fold ys) := by
  induction xs with
  | nil =>
    apply unique
    intro p _
    rw [List.nil_append,show fold [] = Effect.linear 0 by rfl,compose,Effect.eval,Nat.add_zero]
  | cons x xs ih => rw [List.cons_append,fold,fold,ih,assoc]

/-- A key valid at a byte end loses information needed by a
    subsequent arbitrary bit count. -/
theorem append_trap :
    let x := Effect.linear 0
    let y := alignAt 0 0
    x.key = y.key ∧ x.prepend 1 ≠ y.prepend 1 := by decide +kernel

end RCompress.Wire.PhaseMap
