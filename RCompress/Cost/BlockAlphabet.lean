import RCompress.Experiments.WideFrame
import RCompress.Cost.OffsetBlock
import RCompress.Formats.Zstd.StreamSeries

namespace RCompress.Zstd.FSE.Wide

theorem physical :
    (final 131068).payload.length = 131072 ∧
    (wire 131068).length = 131098 ∧ rareID 131068 = 1572796 :=
  ⟨blockSize (by decide),size (by decide),by decide⟩

/-- Least exclusive label ceiling for every well-framed block run
    starting without dictionary entropy tables. -/
theorem least (cap : Nat) :
    (∀ (ctx : Context) (blocks : List Block) bits out endState, BlockStream ctx.window blocks bits →
      Decoded ctx noTracks [] blocks out endState → Seq.FitsOffset cap endState.tables) ↔
        Seq.span ≤ cap := by
  constructor
  · intro all
    have bound := all context _ _ _ _ (stream (by decide : 2 ≤ 131068) (by decide)) (decoded (by decide))
    have hit := bound _ rfl 31 (rareID 131068) (slots (by decide : 2 ≤ 131068)).2
    rw [physical.2.2] at hit;rw [Seq.span_value];omega
  · intro room ctx blocks bits out t form run
    intro data matchT i n active
    exact Nat.lt_of_lt_of_le (Seq.fresh form run data matchT i n active) room

theorem allPackets {b : Nat} (lo : 2 ≤ b) (hi : b ≤ 131068)
    (parts : List Bytes) (eq : parts.flatten = wire b) (k : Nat) :
    Incremental.file http k parts = some source ↔ 10 ≤ k := by
  rw [Incremental.file_exact,eq]
  exact ⟨And.right,fun budget => ⟨valid lo hi,budget⟩⟩

end RCompress.Zstd.FSE.Wide
