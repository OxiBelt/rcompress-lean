import RCompress.Prefix.SupportDrop

namespace RCompress.PrefixCode.PM

variable {ws ls : List Nat} {i b : Nat}

theorem positive_active (ws : List Nat) : ∀ n ∈ active ws, 0 < n :=
  fun _ mem => of_decide_eq_true (List.mem_filter.mp mem).2

theorem strict_sparse (depth : 0 < b) (room : (active ws).length ≤ 2^b)
    (many : 2 ≤ (active ws).length) (ok : Fits ls b) (cov : Covers ws ls)
    (skip : width ws i = 0) (pos : 0 < width ls i) :
    pathCost ws (sparse ws b) < pathCost ws ls :=
  penalty depth room many ok cov skip pos (positive_active ws)

theorem no_unused (depth : 0 < b) (room : (active ws).length ≤ 2^b)
    (many : 2 ≤ (active ws).length) (ok : Fits ls b) (cov : Covers ws ls)
    (best : pathCost ws ls ≤ pathCost ws (sparse ws b)) :
    0 < width ls i ↔ 0 < width ws i := by
  constructor
  · intro pos
    by_cases yes : 0 < width ws i
    · exact yes
    · exact False.elim (Nat.not_lt_of_le best (strict_sparse depth room many ok cov
        (by omega : width ws i = 0) pos))
  · exact cov i

end RCompress.PrefixCode.PM
