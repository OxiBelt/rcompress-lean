import RCompress.Formats.Shared.Masks.SourcePool
import RCompress.Formats.Brotli.Segmentation.SnapshotDominance

namespace RCompress.Shared.Masks
open Brotli Brotli.Segment Brotli.Segment.Tile

/-- Each row contributes its number of UInt64 entries. Count only
    actual banks, before they are referenced by logical pages. -/
def rowSlots (rs : Rows) := (rs.toList.map Array.size).sum

def slots (p : Pool) := (p.toList.map rowSlots).sum

def charge (l : Library) (i k : Nat) := Page.usage (l.fetch i) k 28

def extent (l : Library) (caps : Nat → Nat) (n : Nat) :=
  ((List.range n).map fun i => charge l i (caps i)).sum

def footprint (l : Library) (xs : List Need) := extent l (demand xs) l.count

theorem rowEq (m : Tile.Layout) (l : Library) (i k : Nat) :
    rowSlots (generate m l i k) = charge l i k := by
  simp [rowSlots,materialized,Page.rows,List.map_map,Function.comp_def,
    Cached.length,charge,Page.usage]

theorem physical (m : Tile.Layout) (l : Library) (xs : List Need) :
    slots (allocate m l xs) = footprint l xs := by
  simp only [slots,allocate,Array.toList_map,Array.toList_range,List.map_map,footprint,extent]
  apply congrArg (List.sum (α := Nat))
  apply List.map_congr_left
  intro i h
  simp only [Function.comp_apply,cap xs (List.mem_range.mp h),Option.getD_some,rowEq]

theorem next (l : Library) (caps : Nat → Nat) (n : Nat) :
    extent l caps (n+1) = extent l caps n+charge l n (caps n) := by
  simp [extent,List.range_succ]

theorem equalTo (l : Library) (a b : Nat → Nat) (k : Nat) (h : ∀ i, i < k → a i = b i) :
    extent l a k = extent l b k := by
  unfold extent
  apply congrArg (List.sum (α := Nat))
  exact List.map_congr_left fun i hi => congrArg (charge l i) (h i (List.mem_range.mp hi))

theorem grow (l : Library) (i : Nat) {a b : Nat} (le : a ≤ b) :
    charge l i a ≤ charge l i b := by
  rcases Nat.lt_or_eq_of_le le with lt|rfl
  · exact (Tile.Bank.progress _ lt _).1
  · exact Nat.le_refl _

theorem perSlot (l : Library) (i k : Nat) : charge l i k ≤ 28*k :=
  (Page.charges ..).1

theorem empty (l : Library) (i : Nat) : charge l i 0 = 0 := by
  have := perSlot l i 0
  omega

theorem zero (l : Library) (k : Nat) : extent l (demand []) k = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [next,ih,demand,empty]

end RCompress.Shared.Masks
