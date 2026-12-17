import RCompress.Algorithms.Seeds.IndexedSeed

namespace RCompress.LZ.Seed

/-- Equal cost per logical destination slot. A slice materializes
    its result, a concatenation its full length, with no alias rebate. -/
def fillWrites (w n : Nat) := w + min w n
def cutWrites (w n : Nat) := if w < n then w else 0
def padWrites (w n : Nat) :=
  cutWrites w n + if min w n = w then 0 else w - min w n + w
def slotWrites (w n : Nat) := if n = w then 0 else w

theorem padThreshold (w n : Nat) :
    (padWrites w n < fillWrites w n ↔ 0 < w ∧ w < 2*n) ∧
    (padWrites w n = fillWrites w n ↔ w = 0 ∨ w = 2*n) := by
  unfold padWrites cutWrites fillWrites
  split <;> split <;> omega

theorem slotThreshold (w n : Nat) :
    slotWrites w n ≤ padWrites w n ∧ slotWrites w n ≤ fillWrites w n ∧
    (slotWrites w n < padWrites w n ↔ n < w) ∧
    (slotWrites w n < fillWrites w n ↔ 0 < min w n) := by
  unfold padWrites cutWrites fillWrites slotWrites
  split <;> split <;> split <;> omega

theorem bill (w : Nat) (a : Array UInt8) :
    fillWrites w a.size = w + (retain w a.toList).length ∧
    padWrites w a.size = cutWrites w a.size + (if (recent w a).size = w then 0 else
      (Array.replicate (w-(recent w a).size) (0 : UInt8)).size +
        (recent w a ++ Array.replicate (w-(recent w a).size) (0 : UInt8)).size) ∧
    slotWrites w a.size = (if a.size = w then 0 else (slots w a).size) := by
  simp only [fillWrites,padWrites,slotWrites,extent,retain_length,Array.length_toList,
    Array.size_append,Array.size_replicate,slots,Array.size_ofFn]
  rw [Nat.add_sub_of_le (Nat.min_le_left w a.size)]
  exact ⟨trivial,rfl,trivial⟩

end RCompress.LZ.Seed
