import RCompress.Formats.Zlib.Preset.ExampleClasses

namespace RCompress.Zlib.Preset
open Wire LZ

/-- Two presets that agree at precisely the positions in the chosen final suffix. -/
def a (tail : Bytes) := [1,2,1]++tail
def z (tail : Bytes) := [2,0,2]++tail

theorem paired (t : Bytes) : Adler.digest (a t) = Adler.digest (z t) := by
  have base : Adler.run Adler.start [1,2,1] = Adler.run Adler.start [2,0,2] := by decide +kernel
  rw [Adler.digest,Adler.digest,a,z,Adler.run_append,Adler.run_append,base]

theorem lastPositions {w : Nat} {t : Bytes} (le : w ≤ t.length) (x : Bytes) :
    retain w (x++t) = retain w t := by
  rw [Credit.suffix,show w-t.length = 0 by omega]
  simp [retain]

theorem exposed (t : Bytes) : slot (a t) t.length = some 1 ∧ slot (z t) t.length = some 2 := by
  simp [slot,a,z]

theorem visiblePair (t : Bytes) (w : Nat) : retain w (a t) = retain w (z t) ↔ w ≤ t.length := by
  constructor
  · intro eq
    apply Nat.le_of_not_gt
    intro beyond
    have hit := (visible ..).mp eq t.length beyond
    rw [(exposed t).1,(exposed t).2] at hit
    contradiction
  · intro le;rw [a,z,lastPositions le,lastPositions le]

theorem available (t : Bytes) (cap : Nat) :
    shared cap (a t) (z t) = min cap t.length := by
  have hi := (divergence cap (a t) (z t)).1
  apply Nat.le_antisymm
  · have eq := (through hi (a t) (z t)).mp (Nat.le_refl _)
    exact Nat.le_min.mpr ⟨hi,(visiblePair ..).mp eq⟩
  · exact (through (Nat.min_le_left ..) _ _).mpr ((visiblePair ..).mpr (Nat.min_le_right ..))

theorem allLevels (k : Nat) (le : k ≤ 32768) :
    ∃ d e, Adler.digest d = Adler.digest e ∧ (compare d e).equalSlots = k := by
  let t : Bytes := List.replicate k 99
  refine ⟨a t,z t,paired t,?_⟩
  rw [compare,equalSlots,available,List.length_replicate,Nat.min_eq_right le]

end RCompress.Zlib.Preset
