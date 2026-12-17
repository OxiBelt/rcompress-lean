import RCompress.Formats.Brotli.Snapshots.Order.SumCoverage

namespace RCompress.Brotli.Snapshots.OrderDP

namespace Pages
open Wire

namespace Zeta

namespace Counter
variable {α : Type} (c : Counter α)

def visit (k m : Nat) (a : Array α) : Array α :=
  if m.testBit k then a.setIfInBounds m (c.put (c.combine a k m)) else a

def advance (k : Nat) (a : Array α) (j : Nat) : Array α :=
  j.fold (fun i _ => c.visit k i) a

def resident (a : Array α) (k : Nat) : Array α := c.advance k a a.size

theorem progress (k : Nat) (a : Array α) (j : Nat) :
    c.advance k a (j+1) = c.visit k j (c.advance k a j) := Nat.fold_succ ..

theorem length (k : Nat) (a : Array α) (j : Nat) :
    (c.advance k a j).size = a.size := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [progress,visit]
    split
    · rw [Array.size_setIfInBounds,ih]
    · exact ih

theorem offSource {m k : Nat} (on : m.testBit k) : (drop m k).testBit k = false := by
  simp [drop,on]

theorem unchanged (k : Nat) (a : Array α) (j m : Nat)
    (skip : j ≤ m ∨ m.testBit k = false) : (c.advance k a j)[m]? = a[m]? := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [progress,visit]
    have h : j ≤ m ∨ m.testBit k = false := skip.imp_left (fun _ => by omega)
    split
    next on =>
      have ne : j ≠ m := by rintro rfl;simp [on] at skip;omega
      rw [Array.getElem?_setIfInBounds,ite_eq_right ne,ih h]
    next => exact ih h

theorem forward (k : Nat) (a : Array α) (m : Nat) (on : m.testBit k) :
    c.combine (c.advance k a m) k m = c.combine a k m := by
  simp only [combine,read,c.unchanged k a m m (.inl (Nat.le_refl _)),
    c.unchanged k a m (drop m k) (.inr (offSource on))]

theorem changed (k : Nat) (a : Array α) {j m : Nat} (low : m < a.size)
    (passed : m < j) (on : m.testBit k) :
    (c.advance k a j)[m]? = some (c.put (c.combine a k m)) := by
  induction j with
  | zero => omega
  | succ j ih =>
    rw [progress,visit]
    by_cases eq : j = m
    · subst j
      rw [ite_eq_left on,Array.getElem?_setIfInBounds,ite_eq_left rfl,length,
        ite_eq_left low,forward c k a m on]
    · split
      · rw [Array.getElem?_setIfInBounds,ite_eq_right eq];exact ih (by omega)
      · exact ih (by omega)

end Counter

end Zeta

end Pages

end RCompress.Brotli.Snapshots.OrderDP
