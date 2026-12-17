import RCompress.Algorithms.Reservation.CompactAggregate

namespace RCompress.LZ.Reservation.Compact

variable {a : Buffer.History} {w : Nat} {plan : List Nat} {h : Bytes}

/-- Extra work is possible only at the final capacity and only if
    the next batch exceeds that capacity. Spare cells by themselves
    can never justify the shortcut. -/
theorem onlyFull (ok : Buffer.Holds a w plan h) (xs : Array UInt8) :
    saved a.control.bill (push a xs).control.bill xs.size =
      if a.ring.cells.size = w then xs.size-w else 0 := by
  rw [pushEq,saved]
  have ⟨paid,le,_⟩ := ok.size
  have fresh := Buffer.Batch.pushed ok xs
  have ⟨paid',le',used⟩ := fresh.size
  have bound := fresh.2.used
  have mono := (Buffer.Batch.stepBounds ok xs).priced.1
  rw [List.length_append,Array.length_toList (xs := xs)] at used bound
  split <;> split <;> omega

theorem exactSaving (ok : Buffer.Holds a w plan h) (xs : Array UInt8) :
    work a.control.bill (push a xs).control.bill xs.size +
      (if a.ring.cells.size = w then xs.size-w else 0) =
        Buffer.Batch.work a.control.bill (push a xs).control.bill xs.size := by
  rw [← onlyFull ok xs];exact (saving ..).1

theorem improves (ok : Buffer.Holds a w plan h) (xs : Array UInt8) :
    work a.control.bill (push a xs).control.bill xs.size <
      Buffer.Batch.work a.control.bill (push a xs).control.bill xs.size ↔
        a.ring.cells.size = w ∧ w < xs.size := by
  have eq := exactSaving ok xs
  split at eq <;> omega

end RCompress.LZ.Reservation.Compact
