

import RCompress.Core.RingPlace

namespace RCompress.LZ.Seed

/-- Materialize only the gap. At exact size keep the underlying array. -/
def padded (w : Nat) (a : Array UInt8) : Ring :=
  if a.size = w then Ring.wrap a
  else ⟨a ++ Array.replicate (w-a.size) 0, a.size, a.size⟩

theorem fresh {w : Nat} {a : Array UInt8} (limit : a.size ≤ w) :
    padded w a = (Ring.create w).load a.toList := by
  by_cases z : w = 0
  · subst w
    have nil : a = #[] := Array.eq_empty_of_size_eq_zero (by omega)
    simp [padded,nil,Ring.load,Ring.create,Ring.wrap]
  have cell : Ring.paste (Array.replicate w 0) 0 a =
      a ++ Array.replicate (w-a.size) 0 := by
    rw [← Array.toList_inj,Ring.paste_list]
    simp
  rw [← Ring.place_eq (by simp [Ring.create];omega) (by simp [Ring.create])
    (by simpa [Ring.create])]
  by_cases full : a.size = w
  · simp [padded,full,Ring.wrap,Ring.place,Ring.create,cell]
  · have lt : a.size < w := by omega
    simp [padded,full,Ring.place,Ring.create,cell,lt,Nat.min_eq_right limit]

theorem representation {w : Nat} {a : Array UInt8} (limit : a.size ≤ w) :
    (padded w a).cells.toList = a.toList ++ List.replicate (w-a.size) 0 ∧
    (padded w a).used = a.size ∧
    (padded w a).cursor = (if a.size < w then a.size else 0) := by
  by_cases full : a.size = w
  · simp [padded,full,Ring.wrap]
  · simp [padded,full,show a.size < w by omega]

end RCompress.LZ.Seed
