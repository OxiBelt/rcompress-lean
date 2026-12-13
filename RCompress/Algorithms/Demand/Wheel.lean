import RCompress.Algorithms.Demand.FetchBank
import RCompress.Cost.RecentTrace

namespace RCompress.LZ.Demand

/-- Retaining both endpoints of a distance w needs w+1 distinct slots. -/
structure Wheel (α : Type) (w : Nat) where
  cells : Array α
  full : cells.size = w+1

namespace Wheel
variable {α : Type} {w : Nat}

def new (w : Nat) (zero : α) : Wheel α w :=
  ⟨Array.replicate (w+1) zero,Array.size_replicate⟩

theorem inside (s : Wheel α w) (i : Nat) : i%(w+1) < s.cells.size := by
  rw [s.full];exact Nat.mod_lt _ (Nat.zero_lt_succ _)

def read (s : Wheel α w) (i : Nat) := s.cells[i%(w+1)]'(inside s i)

def save (s : Wheel α w) (i : Nat) (x : α) : Wheel α w :=
  ⟨s.cells.set (i%(w+1)) x (inside s i),by rw [Array.size_set,s.full]⟩

theorem protect {i j : Nat} (ne : j ≠ i) (a : i ≤ j+w) (b : j ≤ i+w) :
    i%(w+1) ≠ j%(w+1) := by
  rcases Nat.lt_or_gt_of_ne ne with lt|lt
  · exact PhaseCache.distinct (by omega) lt (by omega)
  · exact (PhaseCache.distinct (by omega) lt (by omega)).symm

def bank (α : Type) (w : Nat) : Bank α (Wheel α w) where
  read := read
  save := save
  retain := w
  writes c i _a := Array.getElem_set_self (inside c i)
  keeps c i _a j ne h t := Array.getElem_set_ne (inside c i) (inside c j) (protect ne h t)

end Wheel
end RCompress.LZ.Demand
