import RCompress.Algorithms.Waves.DirectGreedy

namespace RCompress.LZ.Wave.Direct

/-- A suffix costs price when the incoming wave is closed.
    Occupancies through room save exactly one charged issue. -/
structure Back where
  price : Nat
  room : Nat
  deriving Repr, DecidableEq, BEq, Inhabited

namespace Back

def Good (w : Nat) (z : Back) := z.room < w ∧ (z.price = 0 → z.room = 0)

def value (z : Back) (a : Carry) :=
  a.issued + (if a.used ≤ z.room then z.price-1 else z.price)

def empty : Back := ⟨0,0⟩

def insert (k : Nat) (z : Back) :=
  if z.room = 0 then Back.mk (z.price+1) (k-1)
  else ⟨z.price,min k z.room - 1⟩

def summarize (w : Nat) (xs : List Op) :=
  xs.foldr (fun x z => insert (capacity w x) z) empty

variable {w k : Nat} {z : Back} {a : Carry}

theorem initial (wide : 0 < w) : Good w empty := ⟨wide,fun _ => rfl⟩

theorem next (ok : Good w z) (le : k ≤ w) :
    Good w (insert k z) := by
  unfold Good insert at *;split <;> dsimp only <;> omega

theorem step (ok : Good w z) (live : 0 < a.used) (k : Nat) :
    (insert k z).value a = z.value (offer a k) := by
  unfold Good at ok
  by_cases hr : z.room = 0 <;> by_cases hk : a.used < k <;>
    simp only [value,insert,offer,hr,hk,ite_true,ite_false] <;>
      (repeat' first | omega | split)

end Back
end RCompress.LZ.Wave.Direct

namespace RCompress.LZ.Wave.Direct.Back

variable {w : Nat} {z : Back} {a : Carry} {xs : List Op}

theorem value_start (ok : Good w z) : z.value (start w) = z.price := by
  rw [value,ite_eq_right (show ¬(start w).used ≤ z.room from Nat.not_le_of_gt ok.1)]
  exact Nat.zero_add _

theorem value_empty (a : Carry) : empty.value a = a.issued := by
  simp [empty,value]

theorem good (wide : 0 < w) (xs : List Op) : Good w (summarize w xs) := by
  induction xs with
  | nil => exact initial wide
  | cons x xs ih => exact next ih (cap ..)

theorem read (wide : 0 < w) (active : Active w xs) (live : 0 < a.used) :
    (summarize w xs).value a = (scan w a xs).issued := by
  induction xs generalizing a with
  | nil => exact value_empty _
  | cons x xs ih =>
    have ⟨pos,rest⟩ := List.forall_mem_cons.mp active
    rw [summarize,List.foldr_cons,← summarize,step (good wide xs) live]
    exact ih rest (next_used pos).1

theorem count (wide : 0 < w) (active : Active w xs) :
    (summarize w xs).price = Direct.count w xs := by
  rw [← value_start (good wide xs)]
  exact read wide active wide

theorem optimal (wide : 0 < w) (active : Active w xs) :
    let z := summarize w xs
    Schedule [mode w] xs (plan w xs) ∧ (plan w xs).length = z.price ∧
      ∀ tasks, Schedule [mode w] xs tasks → z.price ≤ tasks.length := by
  have ⟨yes,len,best⟩ := Direct.optimal active
  dsimp only
  rw [count wide active,← len]
  exact ⟨yes,rfl,best⟩

end RCompress.LZ.Wave.Direct.Back
