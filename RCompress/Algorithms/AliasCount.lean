import RCompress.Formats.Zstd.CountNormalize

namespace RCompress.Zstd.Seq.Count

def gain (p : Rule) (bs : Bytes) := bs.length-(shrink p bs).length

theorem discount (p : Rule) (xs : Bytes) :
    gain p (xs.take 2) + (shrink p xs).length = xs.length := by
  rcases xs with _|⟨x,_|⟨y,ys⟩⟩
  · rfl
  · simp [gain,shrink]
  by_cases eq : x = 128
  · subst x
    simp [gain,shrink]
    split <;> simp <;> omega
  · simp [gain,shrink,eq]

theorem no_change {p : Rule} {xs : Bytes}
    (ok : (shrink p xs).length = xs.length) : shrink p xs = xs := by
  unfold shrink at *
  split <;> try rfl
  split <;> first | rfl | simp_all

end RCompress.Zstd.Seq.Count
