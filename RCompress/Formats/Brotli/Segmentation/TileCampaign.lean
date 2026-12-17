import RCompress.Formats.Brotli.Segmentation.PreparedStream
import RCompress.Formats.Brotli.Segmentation.SnapshotGap
import RCompress.Formats.Brotli.Reference.WideVectors

namespace RCompress.Brotli.Segment

namespace Tile
open Lane

namespace Installed
open Brotli.Singleton

variable {s : Standard} {large : Bool} {file : Shared.File} {n id k : Nat}
  {out raw : Bytes}

theorem ordinaryWord (m : Layout) (limit : Nat)
    (hit : s.dict.Ref n id out) (lo : 4 ≤ n) (hi : n ≤ 24) (pos : 0 < out.length)
    (budget : out.length ≤ k) :
    plain m limit s k (Singleton.encode emptyFile n id out.length) = some out :=
  (plainSpec m limit).mpr ⟨budget,builtin hit lo hi pos⟩

theorem sharedWord (m : Layout) (limit : Nat)
    (hit : SourceHit s large file n id out)
    (word : Shared.File.WireWord large file raw) (pos : 0 < out.length) :
    shared m limit s large raw k (Singleton.encode file n id out.length) =
      if out.length ≤ k then some out else none := by
  rw [sharedEq,exactBudget hit word pos]

/-- The writer still minimizes encoded length among the one-reference
    spellings at this base length and this or any larger ordinal. -/
theorem shortest (m : Layout) (limit : Nat)
    (hit : SourceHit s large file n id out) (pos : 0 < out.length) (budget : out.length ≤ k) :
    let bits := Singleton.encode file n id out.length
    shared m limit s large file.put k bits = some out ∧
      ∀ j, id ≤ j → ∀ other, Spelling s large file n j out other → bits.length ≤ other.length := by
  simp only [sharedEq]
  exact ⟨Singleton.roundtrip hit pos budget,(optimalAt hit pos).2⟩

end Installed

end Tile

end RCompress.Brotli.Segment
