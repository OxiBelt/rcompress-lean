import RCompress.Formats.Zlib.Preset.VisibleThreshold

namespace RCompress.Zlib.Preset
open Wire LZ

namespace Signature

/-- Zero requires no distinguishing file. One requests only DICTID.
    Larger values encode successive visible-history thresholds. -/
def demand (info b k : Nat) : Nat :=
  if b < 2 then 0 else if k < 3 ∨ b < 3 then 1 else
  if b = 3 then 2 else if b = 4 then min (info+3) 7 else info+3

theorem possible {m : Header} (valid : m.Valid) :
    m.window ∈ levels ∧ 256 ≤ m.window ∧ tier m.window = m.info+3 ∧
    tier (min m.window 4096) = min (m.info+3) 7 := by
  have h : ∀ i : Fin 8,
      let w := 2^(8+i.val)
      w ∈ levels ∧ 256 ≤ w ∧ tier w = i.val+3 ∧
        tier (min w 4096) = min (i.val+3) 7 := by decide +kernel
  exact h ⟨m.info,Nat.lt_succ_of_le valid.1⟩

theorem visibleRange {m : Header} (valid : m.Valid) (b k : Nat) :
    need m.window b k ∈ levels := by
  have h := (possible valid).1
  have available : radius b ∈ levels := by
    unfold radius
    split
    · decide
    · split
      · decide
      · split <;> decide
  rw [need]
  split
  · decide
  · rw [reach]
    rcases Nat.le_total m.window (radius b) with a|a
    · rwa [Nat.min_eq_left a]
    · rwa [Nat.min_eq_right a]

theorem lookup {m : Header} (valid : m.Valid) (b k : Nat) :
    demand m.info b k = if b < 2 then 0 else tier (need m.window b k) := by
  obtain ⟨_,low,hi,mid⟩ := possible valid
  have first : tier 0 = 1 := by decide
  have next : tier 16 = 2 := by decide
  have last := window valid
  rw [demand]
  split
  · rfl
  · rw [need,reach,radius]
    by_cases short : k < 3
    · simp [short,first]
    · simp only [short,false_or,↓reduceIte]
      split
      · simp [first]
      · split
        · rw [Nat.min_eq_right (by omega : 16 ≤ m.window),next]
        · split
          · exact mid.symm
          · rw [Nat.min_eq_left last,hi]

end Signature

end RCompress.Zlib.Preset
