import RCompress.Formats.Zstd.Templates.Schedule.Robust.EliminateLoss

namespace RCompress.Zstd.Templates.Schedule
open Huffman

namespace Robust

theorem exactSeries (b h w : Nat) (xs : Bytes) (rule : WindowRule) (limit : Nat) :
    readSeriesFast (Group.profile rule) limit (encode b h w xs) =
      if xs.length ≤ limit then some xs else none := by
  split
  next le => exact roundtrip b h w xs rule le
  next insufficient =>
    cases got : readSeriesFast (Group.profile rule) limit (encode b h w xs) with
    | none => rfl
    | some ys =>
      obtain ⟨ok,cap⟩ := (Templates.exact ..).mp got
      have big := roundtrip b h w xs rule (k := limit+xs.length) (by omega)
      have other := (Templates.exact ..).mpr ⟨ok,show ys.length ≤ limit+xs.length by omega⟩
      have same := Option.some.inj (other.symm.trans big)
      subst ys
      exact (insufficient cap).elim

theorem pair (b h w c m n : Nat) (xs ys : Bytes) (rule : WindowRule) :
    readSeriesFast (Group.profile rule) (xs.length+ys.length)
      (encode b h w xs ++ encode c m n ys) = some (xs++ys) := by
  have x := ((Templates.exact ..).mp (roundtrip b h w xs rule (Nat.le_refl _))).1
  have y := ((Templates.exact ..).mp (roundtrip c m n ys rule (Nat.le_refl _))).1
  exact (Templates.exact ..).mpr ⟨stream_join x y,Nat.le_of_eq List.length_append⟩

end Robust

end RCompress.Zstd.Templates.Schedule
