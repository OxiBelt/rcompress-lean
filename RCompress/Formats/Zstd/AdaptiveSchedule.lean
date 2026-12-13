import RCompress.Formats.Zstd.CutFrame
import RCompress.Cost.CacheCredit

namespace RCompress.Zstd.Schedule
open Retention

def guarded (src : Group.Source) (n : Nat) (xs : Bytes) : Bytes × Nat :=
  let options := trained xs
  let shared := options.head?.map Seed.book
  let gs := setup true (fun ys => pair ys ++ options) src n xs
  let result := fast (Cut.route gs shared none) gs
  (render result.1,result.2)

theorem same (src : Group.Source) (n : Nat) (xs : Bytes) :
    (guarded src n xs).1 = frame (augmented xs) src n xs := by
  let gs := setup true (augmented xs) src n xs
  exact identical true (Cut.route gs ((trained xs).head?.map Seed.book) none) (augmented xs) src n xs

theorem bounded (src : Group.Source) (n : Nat) (xs : Bytes) :
    (guarded src n xs).2 ≤ work (prepare (augmented xs) src n xs) := by
  have le := Cut.guarded (setup true (augmented xs) src n xs)
    ((trained xs).head?.map Seed.book) none
  rw [setup_eq] at le
  exact le

end RCompress.Zstd.Schedule
