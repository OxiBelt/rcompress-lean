import RCompress.Prefix.SliceCode

namespace RCompress.PrefixCode.Threshold.Slice

def countRow (B j : Nat) :=
  ((List.range (ceiling j-1)).map (fun i => span B j (i+2))).sum

def slots (B : Nat) := ((List.range 8).map (countRow B)).sum

def cells {w : Nat} (t : Table w) :=
  (t.toList.map (fun row => (row.toList.map Array.size).sum)).sum

def directory {w : Nat} (t : Table w) := (t.toList.map Array.size).sum

theorem entries (c : Cache.Cache) (B w : Nat) :
    directory (make c B w) = 374 := by
  simp only [directory,make,List.toList_toArray,List.map_map,Function.comp_def,
    makeRow,List.size_toArray,List.length_map,List.length_range]
  decide +kernel

theorem shape (c : Cache.Cache) (B w : Nat) :
    cells (make c B w) = slots B := by
  simp [cells,make,makeRow,band,slots,List.map_map,Function.comp_def]
  rfl

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2400000 in
theorem totals : slots 254 = 25615 ∧ slots 127 = 9870 := by
  decide +kernel

theorem gain (n : Nat) : slots 254 * 36 + n * 36 ≤ n * 56 ↔ 46107 ≤ n := by
  rw [totals.1]; omega

theorem direct_gain (n : Nat) : slots 127 * 32 + n * 32 ≤ n * 56 ↔ 13160 ≤ n := by
  rw [totals.2]; omega

/-- One 16-bit cell offset per band, implicit starts and one
    whole number of bytes per cell and key. -/
theorem byte_cost (n : Nat) :
    slots 254 * 5 + 374 * 2 + n * 5 ≤ n * 7 ↔ 64412 ≤ n := by
  rw [totals.1]; omega

theorem direct_bytes (n : Nat) :
    slots 127 * 4 + 374 * 2 + n * 4 ≤ n * 7 ↔ 13410 ≤ n := by
  rw [totals.2]; omega

end RCompress.PrefixCode.Threshold.Slice
