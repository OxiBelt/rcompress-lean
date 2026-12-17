import RCompress.Algorithms.Seeds.SeedSurface

namespace RCompress.LZ.Seed

/-- Reuse the input when the complete array is live. -/
def recent (w : Nat) (a : Array UInt8) :=
  if w < a.size then a.extract (a.size-w) a.size else a

theorem suffix (w : Nat) (a : Array UInt8) :
    (recent w a).toList = retain w a.toList := by
  unfold recent retain
  split
  · rw [Ring.clipped,Array.length_toList]
  · rw [Array.length_toList,Nat.sub_eq_zero_of_le (by omega),List.drop_zero]

theorem extent (w : Nat) (a : Array UInt8) :
    (recent w a).size = min w a.size := by
  simpa [retain_length] using congrArg List.length (suffix w a)

theorem translate (w : Nat) (a : Array UInt8) (i : Nat) :
    (recent w a)[i]? = a[a.size-w+i]? := by
  rw [← Array.getElem?_toList,suffix,retain,List.getElem?_drop,Array.length_toList,
    Array.getElem?_toList]

theorem recentNest (w u : Nat) (a : Array UInt8) :
    recent w (recent u a) = recent (min w u) a := by
  rw [← Array.toList_inj,suffix,suffix,suffix,retain,retain,retain,List.length_drop,List.drop_drop]
  congr 1
  omega

end RCompress.LZ.Seed
