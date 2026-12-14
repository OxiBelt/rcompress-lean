import RCompress.Cost.ZstdExtremal
import RCompress.Formats.Zstd.InspectStream

namespace RCompress.Zstd.Inspect

theorem bound {p : Policy} {k n : Nat} {xs : Bytes} (ok : size p k xs = some n) :
    n ≤ min k (Expansion.maximum xs.length) := by
  obtain ⟨out,run,rfl,cap⟩ := size_iff.mp ok
  exact Nat.le_min.mpr ⟨cap,Expansion.bound run⟩

theorem sharp {m : Nat} (enough : 8 ≤ m) (k : Nat) :
    size http k (Expansion.witness m) =
      if Expansion.maximum m ≤ k then some (Expansion.maximum m) else none := by
  split
  next le =>
    refine size_iff.mpr ⟨_,(Expansion.sharp enough).2,List.length_replicate,le⟩
  next denied =>
    rw [size_eq]
    have : decode http k (Expansion.witness m) = none := by
      cases eq : decode http k (Expansion.witness m) with
      | none => rfl
      | some out => exact False.elim (denied ((Expansion.fits enough k).mp (by simp [eq])))
    rw [this]; rfl

end RCompress.Zstd.Inspect
