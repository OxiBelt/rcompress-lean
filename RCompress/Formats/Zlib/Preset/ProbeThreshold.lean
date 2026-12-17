import RCompress.Formats.Zlib.Preset.FirstObservation

namespace RCompress.Zlib.Preset
open Wire LZ

/-- Number of possible backward addresses as a function of input bytes.
    This ignores a smaller declared window and insufficient output credit. -/
def radius (b : Nat) := if b < 3 then 0 else if b = 3 then 16 else if b = 4 then 4096 else 32768

def reach (w b : Nat) := min w (radius b)

theorem ordered {i j : Nat} (le : i ≤ j) (cap : j < 32768) :
    (probe i).length ≤ (probe j).length := by
  have h := Deflate.fixed_ordered (i+1) (j+1) 3 (by omega) (by omega)
    ⟨cap,by decide,by decide,by decide⟩
  rw [cost,cost];omega

theorem transitions :
    (probe 15).length = 3 ∧ (probe 16).length = 4 ∧
      (probe 4095).length = 4 ∧ (probe 4096).length = 5 := by
  simp only [cost]
  decide +kernel

theorem tiers {i : Nat} (cap : i < 32768) :
    (probe i).length = if i < 16 then 3 else if i < 4096 then 4 else 5 := by
  obtain ⟨a,b,c,d⟩ := transitions
  have h := length cap
  split
  next =>
    have := ordered (i := i) (j := 15) (by omega) (by decide)
    omega
  next =>
    split
    next =>
      have low := ordered (i := 16) (by omega) cap
      have hi := ordered (i := i) (j := 4095) (by omega) (by decide)
      omega
    next =>
      have := ordered (i := 4096) (by omega) cap
      omega

theorem fits {i : Nat} (cap : i < 32768) (b : Nat) :
    (probe i).length ≤ b ↔ i < radius b := by
  rw [tiers cap,radius]
  repeat' first | omega | split

theorem bounded (b : Nat) : radius b ≤ 32768 := by
  unfold radius
  repeat' first | omega | split

end RCompress.Zlib.Preset
