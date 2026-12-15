import RCompress.Cost.LongConcavity

namespace RCompress.Deflate.Describe.Number.Cache

def column (r s d : Nat) (xs : List Batch) : Curve :=
  fun i => evaluate i (xs.map (fun b => endpoint r s d b.size))

theorem schedule {r s d : Nat} (a : r ≤ 7) (b : s ≤ 7) (e : d ≤ 7) (xs : List Batch) :
    Regular (Finite.All.weight xs) xs.length (column r s d xs) := by
  induction xs with
  | nil => exact blank
  | cons x xs ih =>
    have step := (shape a b e x.size).add ih
    simp only [Finite.All.weight,List.map_cons,List.sum_cons,List.length_cons]
    rw [Nat.add_comm xs.length]
    apply congr step
    intro i small
    simp only [column,List.map_cons,evaluate,sum,replay_fast _ _ _ _ small]

theorem price_shape {r s d : Nat} (a : r ≤ 7) (b : s ≤ 7) (e : d ≤ 7) (bs : List Batch) :
    let zeros := Joint.group bs 0
    Regular (Finite.All.weight zeros) zeros.length (fun l => Joint.zeros bs r s l d) := by
  apply congr (schedule a b e (Joint.group bs 0))
  exact fun _ low => response bs r s d (Nat.lt_succ_of_le low)

end RCompress.Deflate.Describe.Number.Cache
