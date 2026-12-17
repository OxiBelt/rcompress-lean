import RCompress.Algorithms.Seeds.PaddedInitial

import RCompress.Core.TapeReach

namespace RCompress.LZ.Seed

/-- A snapshot may occupy less than the policy window. Keep exact
    occupancy, use current output separately and drain at a cut. -/
def compact (w : Nat) (a : Array UInt8) : Tape := ⟨Ring.wrap (recent w a),#[]⟩

theorem staged (w : Nat) (a : Array UInt8) :
    (compact w a).Staged w a.toList a.toList :=
  ⟨Ring.packed (suffix w a),by simp [compact]⟩

theorem storage (w : Nat) (a : Array UInt8) :
    (compact w a).base.cells.size = min w a.size ∧
    (compact w a).base.used = min w a.size ∧
    (compact w a).available = (direct w a).available := by
  have repr := representation (a := recent w a) (w := w) (by rw [extent];omega)
  simp [compact,Ring.wrap,Tape.available,direct,fixed,repr.2.1,extent]

theorem sameStart (w : Nat) (a : Array UInt8) :
    compact w a = direct w a ↔ w ≤ a.size := by
  constructor
  · intro eq
    have size := (storage w a).1
    rw [eq,direct,fixedEq] at size
    change (Ring.start w a.toList).cells.size = _ at size
    rw [(Ring.restored w a.toList).capacity] at size
    omega
  · intro large
    simp [compact,direct,fixed,padded,extent,Nat.min_eq_left large]

theorem saved (w : Nat) (a : Array UInt8) :
    (direct w a).base.cells.size - (compact w a).base.cells.size = w - a.size := by
  rw [(storage w a).1,direct,fixedEq]
  change (Ring.start w a.toList).cells.size - _ = _
  rw [(Ring.restored w a.toList).capacity]
  omega

end RCompress.LZ.Seed
