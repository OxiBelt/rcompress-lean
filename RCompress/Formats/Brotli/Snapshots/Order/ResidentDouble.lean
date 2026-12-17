import RCompress.Formats.Brotli.Snapshots.Order.SupportDouble

namespace RCompress.Brotli.Snapshots.OrderDP

namespace Pages
open Wire

namespace Tail

namespace Prune

namespace Ranges

open Zeta
variable {α : Type} {c : Counter α} {n w u : Nat} {xs : List Nat} {a : Array α}

def sweep (c : Counter α) (a : Array α) (w k : Nat) :=
  k.fold (fun j _ prev => prev.setIfInBounds j (combined c prev w j)) a

def resident (c : Counter α) (a : Array α) (w : Nat) := sweep c a w a.size

theorem succ (c : Counter α) (a : Array α) (w k : Nat) :
    sweep c a w (k+1) = (sweep c a w k).setIfInBounds k
      (combined c (sweep c a w k) w k) := Nat.fold_succ ..

theorem extent (c : Counter α) (a : Array α) (w k : Nat) :
    (sweep c a w k).size = a.size := by
  induction k with
  | zero => rfl
  | succ k ih => rw [succ,Array.size_setIfInBounds,ih]

theorem fresh {j k : Nat} (le : k ≤ j) :
    (sweep c a w k)[j]? = a[j]? := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [succ,Array.getElem?_setIfInBounds,ite_eq_right (by omega : k ≠ j),ih (by omega)]

theorem progress (c : Counter α) (a : Array α) (w j : Nat) :
    combined c (sweep c a w j) w j = combined c a w j := by
  rw [combined,combined]
  simp only [Counter.read,fresh (Nat.le_refl j),fresh (Nat.le_add_right j w)]

theorem paid {j k : Nat} (lt : j < k) (low : j < a.size) :
    (sweep c a w k)[j]? = some (combined c a w j) := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [succ,Array.getElem?_setIfInBounds]
    by_cases eq : k = j
    · subst k;rw [ite_eq_left rfl,extent,ite_eq_left low,progress]
    · rw [ite_eq_right eq];exact ih (by omega)

theorem identical (c : Counter α) (a : Array α) (w : Nat) :
    resident c a w = parallel c a w := by
  apply Array.ext_getElem?
  intro j
  by_cases lt : j < a.size
  · rw [resident,paid lt lt,parallel,Array.getElem?_ofFn,dite_eq_left lt]
  · rw [resident,fresh (Nat.le_of_not_gt lt),Array.getElem?_eq_none (by omega : a.size ≤ j),
      parallel,Array.getElem?_ofFn,dite_eq_right lt]

end Ranges

end Prune

end Tail

end Pages

end RCompress.Brotli.Snapshots.OrderDP
