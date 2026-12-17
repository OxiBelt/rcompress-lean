import RCompress.Formats.Brotli.Snapshots.Order.WordTransform
import RCompress.Formats.Brotli.Snapshots.Order.SubsetBounds

namespace RCompress.Brotli.Snapshots.OrderDP

namespace Pages
open Wire

namespace Zeta

/-- The indicator counts a taken write even if the source value is zero. -/
def writes (n k : Nat) := (List.range (2^n)).countP (fun m => m.testBit k)
def additions (n : Nat) := ((List.range n).map (writes n)).sum

def queries (n : Nat) := (List.range (2^n)).countP (active n)

theorem indicator (p : Nat → Bool) (xs : List Nat) :
    xs.countP p = (xs.map fun i => if p i then 1 else 0).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => rw [List.countP_cons,List.map_cons,List.sum_cons,ih,Nat.add_comm]

theorem transfers (n : Nat) : additions n = moves n := by
  unfold additions writes
  simp only [indicator]
  rw [sum_swap (List.range n) (List.range (2^n)) (fun k m => if m.testBit k then 1 else 0)]
  apply congrArg (List.sum (α := Nat))
  apply List.map_congr_left
  intro m _
  exact ((indicator m.testBit _).symm.trans List.countP_eq_length_filter)

theorem estimate (n : Nat) : additions n = n*2^n/2 := by
  rw [transfers,OrderDP.exact]

theorem oneBlock :
    additions 15 = 245760 ∧ additions 16 = 524288 ∧ additions 0 = 0 := by
  simp only [estimate]
  decide +kernel

theorem budget (n : Nat) : queries n ≤ 2^n := by
  simpa [queries] using List.countP_le_length (p := active n) (l := List.range (2^n))

end Zeta

end Pages

end RCompress.Brotli.Snapshots.OrderDP
