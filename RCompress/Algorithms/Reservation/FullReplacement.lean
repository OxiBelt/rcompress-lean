import RCompress.Algorithms.Reservation.LoadedAddresses

namespace RCompress.LZ.Reservation.Compact

def vacant (s : Ring) : Ring := {s with used := 0}

theorem fromEmpty {s : Ring} (ok : s.cursor < max 1 s.cells.size) (xs : Bytes) :
    ((vacant s).load xs).Holds s.cells.size xs := by
  have start : (vacant s).Holds s.cells.size [] :=
    ⟨rfl,ok,by simp [vacant],fun d pos valid => by simp [vacant] at valid;omega⟩
  exact start.load xs

theorem agree {a b : Ring} (data : a.cells = b.cells)
    (cur : a.cursor = b.cursor) (used : a.used = b.used) : a = b := by
  cases a;cases b;congr

/-- A full replacement erases the previous storage and occupancy.
    It does not erase the initial write cursor. -/
theorem overwrite {s t : Ring} (cap : s.cells.size = t.cells.size)
    (same : s.cursor = t.cursor) (ok : s.cursor < max 1 s.cells.size)
    (a : s.used ≤ s.cells.size) (b : t.used ≤ t.cells.size)
    {xs : Bytes} (full : s.cells.size ≤ xs.length) : s.load xs = t.load xs := by
  have other : t.cursor < max 1 t.cells.size := by rwa [← cap,← same]
  have pos : (s.load xs).cursor = (t.load xs).cursor := by
    rw [cursor _ _ ok,cursor _ _ other,cap,same]
  apply agree _ pos
  · rw [occupancy s xs a,occupancy t xs b];omega
  have left := fromEmpty ok xs
  have right := fromEmpty other xs
  rw [← cap] at right
  have ⟨sCells,sCur⟩ := unused (s := s) (t := vacant s) rfl rfl xs
  have ⟨tCells,tCur⟩ := unused (s := t) (t := vacant t) rfl rfl xs
  rw [sCells,tCells]
  exact physical left right full (sCur.symm.trans (pos.trans tCur))

end RCompress.LZ.Reservation.Compact
