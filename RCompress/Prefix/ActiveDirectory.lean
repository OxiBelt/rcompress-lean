import RCompress.Prefix.ActiveLimit

namespace RCompress.PrefixCode.Threshold.Slice.Packed
open Zstd.Huffman

theorem enough32 {B : Nat} (le : B ≤ 136) : Covers B 32 := by
  refine ⟨by omega,?_⟩
  intro j b x live early
  have h := bound live (9-j)
  rw [show 9-j+j+1 = 10 by omega] at h
  have hi := mono_count le 10 1
  rw [neighbors.2.1] at hi
  omega

theorem enough36 {B : Nat} (le : B ≤ 254) : Covers B 36 := by
  refine ⟨le,?_⟩
  intro j b x live early
  have h := bound live (9-j)
  rw [show 9-j+j+1 = 10 by omega] at h
  have hi := mono_count le 10 1
  rw [Series.cardinal] at hi
  omega

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
theorem room :
    allBytes 135 < 65536 ∧ allBytes 136 < 65536 ∧ allBytes 137 < 65536 := by
  decide +kernel

theorem available :
    ∃ t, prepare 136 32 = some t ∧ t.directory.size = 1122 ∧
      t.data.size = allBytes 136 :=
  allocated (enough32 (by decide)) (by decide) room.2.1

theorem active32 {t : Wire.Narrow.Flat} {book : Book} {data : Bytes}
    (built : prepare 136 32 = some t)
    (wire : BookSpec book data) (le : active book.widths ≤ 138) :
    useKey t 136 4227706737 (key t 136 32 book) = some (Validation.compile book) :=
  restore (enough32 (by decide)) built neighbors.2.1 (by decide)
    (from_book wire) ((eligible (from_book wire) 136).mpr le)

end RCompress.PrefixCode.Threshold.Slice.Packed
