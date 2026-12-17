import RCompress.Formats.Zlib.Preset.DecisionStorage

namespace RCompress.Zlib.Preset
open Wire LZ

namespace Signature

/-- A threshold test behaves as an equivalence relation for each fixed query. -/
theorem refl (q : Query) (d : Bytes) : q.Agrees d d := fun _ _ => rfl

theorem symm {q : Query} {d e : Bytes} (h : q.Agrees d e) : q.Agrees e d :=
  fun _ le => (h _ le).symm

theorem trans {q : Query} {d e f : Bytes} (h : q.Agrees d e) (j : q.Agrees e f) :
    q.Agrees d f := fun _ le => (h _ le).trans (j _ le)

theorem atTier (i : Fin 11) (d e : Bytes) : (query i).Agrees d e ↔ i.val ≤ tag d e := by
  rw [test (valid i),value]

theorem identical (d : Bytes) : tag d d = 10 := by
  have low : 10 ≤ tag d d := (atTier ⟨10,by decide⟩ d d).mp (refl _ d)
  have hi := size d d
  omega

theorem reverse (d e : Bytes) : tag d e = tag e d := by
  apply (indistinguishable ..).mp
  exact fun _ _ => ⟨symm,symm⟩

theorem triangle (d e f : Bytes) : min (tag d e) (tag e f) ≤ tag d f := by
  let i : Fin 11 := ⟨min (tag d e) (tag e f),
    Nat.lt_of_le_of_lt (Nat.min_le_left ..) (size d e)⟩
  exact (atTier i d f).mp (trans ((atTier i d e).mpr (Nat.min_le_left ..))
    ((atTier i e f).mpr (Nat.min_le_right ..)))

theorem forced {d e f : Bytes} (lt : tag d e < tag e f) : tag d f = tag d e := by
  have lo := triangle d e f
  have hi := triangle d f e
  rw [reverse f e] at hi
  omega

end Signature

end RCompress.Zlib.Preset
