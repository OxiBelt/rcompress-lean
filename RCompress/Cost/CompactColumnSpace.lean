import RCompress.Formats.Deflate.PackedColumns

namespace RCompress.Deflate.Describe.Number.Cache.Packed

theorem cells (bs : List Batch) (r : Nat) :
    (bank bs r).size = 64 ∧ 40*(bank bs r).size = 320*8 := by simp [bank]

theorem charge {u : Series} (ok : u.Fits) : Stair.load u.slope 5 (Stair.rank u.tail) ≤ 25 := by
  have small := Series.low ok
  have high := Stair.loadBound (n := u.slope) (d := 5) small
  have cap := ok.1
  have le : (max 1 (2*u.slope)).log2 ≤ (52 : Nat).log2 :=
    (Nat.le_log2 (by decide)).mpr (Nat.le_trans (Nat.log2_self_le (by omega)) (by omega))
  have five : (52 : Nat).log2 = 5 := by decide
  omega

theorem space : (8*12)*64 = 768*8 ∧ (8*12-40)*64 = 448*8 := by decide

end RCompress.Deflate.Describe.Number.Cache.Packed
