import RCompress.Formats.Brotli.Snapshots.Order.PartialCoverage

namespace RCompress.Brotli.Snapshots.OrderDP

namespace Pages
open Wire

namespace Zeta

/-- Multiplicities count pages, not distinct bit patterns. -/
def count (xs : List Nat) (k m : Nat) := xs.countP (fun x => fits k x m)

variable {m k n : Nat} {xs : List Nat}

theorem base (xs : List Nat) (m : Nat) : count xs 0 m = xs.count m := by
  simp only [count,List.count_eq_countP]
  congr 1
  funext x
  exact Bool.eq_iff_iff.mpr (by rw [initial,beq_iff_eq])

theorem total (small : ∀ x ∈ xs, x < 2^n) (bounded : m < 2^n) :
    count xs n m = xs.countP (fun x => contains x m) := by
  exact List.countP_congr fun x h => Bool.eq_iff_iff.mp (final (small x h) bounded)

theorem keep (off : m.testBit k = false) (xs : List Nat) :
    count xs (k+1) m = count xs k m := by
  apply List.countP_congr
  intro x _
  rw [lower k x m]
  exact ⟨fun h => ⟨h,(Bool.eq_false_iff.mpr (mt (coords.mp h k).1
    (Bool.eq_false_iff.mp off))).trans off.symm⟩,And.left⟩

theorem split (on : m.testBit k) (xs : List Nat) :
    count xs (k+1) m = count xs k m + count xs k (drop m k) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [count,List.countP_cons] at ih ⊢
    cases e : x.testBit k <;> by_cases h : fits (k+1) x m <;>
      simp [lower k x m,cleared (x := x) on,on,e,h,ih] <;> omega

theorem step (xs : List Nat) (k m : Nat) :
    count xs (k+1) m = if m.testBit k then count xs k m + count xs k (drop m k)
      else count xs k m := by
  cases h : m.testBit k with
  | false => exact keep h xs
  | true => exact split h xs

end Zeta

end Pages

end RCompress.Brotli.Snapshots.OrderDP
