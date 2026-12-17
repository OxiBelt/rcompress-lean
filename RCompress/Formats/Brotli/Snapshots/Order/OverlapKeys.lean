import RCompress.Formats.Brotli.Snapshots.Order.PeriodSavings

namespace RCompress.Brotli.Snapshots.OrderDP

namespace Pages
open Wire

namespace Tail

namespace Prune

namespace Ranges

theorem join (xs ys : List Nat) : key (xs ++ ys) = key xs ||| key ys := by
  induction xs with
  | nil => simp [key]
  | cons x xs ih => rw [List.cons_append,key,key,ih,Nat.or_assoc]

/-- Nested supports absorb the smaller mask. -/
theorem absorb {xs ys : List Nat} (sub : xs ⊆ ys) :
    key xs ||| key ys = key ys := by
  apply Nat.eq_of_testBit_eq
  intro i
  apply Bool.eq_iff_iff.mpr
  rw [Nat.testBit_or,Bool.or_eq_true,bit,bit]
  exact ⟨fun h => h.elim (fun x => sub x) id,Or.inr⟩

theorem partialMask (xs : List Nat) {i j : Nat} (le : i ≤ j) :
    key (xs.take i) ||| key (xs.take j) = key (xs.take j) := by
  apply absorb
  rw [←Nat.min_eq_left le,←List.take_take]
  exact fun _ h => List.mem_of_mem_take h

theorem overlap (xs : List Nat) {s w : Nat} (le : s ≤ w) :
    key (xs.take w) ||| key ((xs.drop s).take w) = key (xs.take (s+w)) := by
  have first : xs.take w = xs.take s ++ (xs.drop s).take (w-s) := by
    rw [←List.take_add,Nat.add_sub_of_le le]
  rw [first,join,Nat.or_assoc,partialMask _ (Nat.sub_le w s),List.take_add,join]

theorem disjoint (xs : List Nat) (k : Nat) :
    key (xs.take k) ||| key ((xs.drop k).take k) = key (xs.take (k+k)) :=
  overlap xs (Nat.le_refl _)

end Ranges

end Prune

end Tail

end Pages

end RCompress.Brotli.Snapshots.OrderDP
