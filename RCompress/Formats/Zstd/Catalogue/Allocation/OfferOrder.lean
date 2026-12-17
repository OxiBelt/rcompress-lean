import RCompress.Formats.Zstd.Catalogue.Allocation.DisplacedSlot

namespace RCompress.Zstd.Catalogue.Allocation
open Relabel

def prioritize (freq : Nat → Nat) (ids : List Nat) :=
  ids.mergeSort (fun i j => freq j ≤ freq i)

def cheapest (slots : List Nat) :=
  slots.mergeSort (fun i j => decide (charge i ≤ charge j))

theorem prioritizePerm (freq : Nat → Nat) (ids : List Nat) : (prioritize freq ids).Perm ids :=
  List.mergeSort_perm ..

theorem cheapestPerm (slots : List Nat) : (cheapest slots).Perm slots :=
  List.mergeSort_perm ..

theorem decreasing (freq : Nat → Nat) (ids : List Nat) :
    ((prioritize freq ids).map freq).Pairwise (· ≥ ·) := by
  rw [prioritize,List.pairwise_map]
  have sorted := List.pairwise_mergeSort (le := fun i j => decide (freq j ≤ freq i))
    (by intros;simp_all only [decide_eq_true_eq];omega)
    (by intros;simp;omega) ids
  simpa only [decide_eq_true_eq] using sorted

theorem increasing (slots : List Nat) :
    (cheapest slots).Pairwise (fun i j => charge i ≤ charge j) := by
  unfold cheapest
  have sorted := List.pairwise_mergeSort (le := fun i j => decide (charge i ≤ charge j))
    (by intros;simp_all only [decide_eq_true_eq];omega)
    (by intros;simp;omega) slots
  simpa only [decide_eq_true_eq] using sorted

theorem tier (id : Nat) : charge id = 0 ∨ charge id = 1 ∨ charge id = 2 ∨ charge id = 4 := by
  unfold charge Retarget.idTag
  repeat' first | split | decide

end RCompress.Zstd.Catalogue.Allocation
