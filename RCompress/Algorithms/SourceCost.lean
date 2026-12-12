import RCompress.Algorithms.Indexed

/-!
One unit per visited list cell up to and including the selected source
versus one unit per valid array lookup. This model excludes length
calculations, indexing arithmetic, construction and writes.
-/
namespace RCompress.LZ

def sourceCells (h d : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => sourceCells h d n + (h-d + n%d + 1)

theorem cell_bounds {d h : Nat} (pos : 0 < d) (avail : d ≤ h) (n : Nat) :
    n*(h-d+1) ≤ sourceCells h d n ∧ sourceCells h d n ≤ n*h := by
  induction n with
  | zero => simp [sourceCells]
  | succ n ih =>
    have := Nat.mod_lt n pos
    rw [sourceCells,Nat.succ_mul,Nat.succ_mul]
    omega

theorem cheaper_sources {h : Buffer} {n d : Nat} (pos : 0 < d) (inside : d < h.size)
    (nonempty : 0 < n) : indexEvents d n h < sourceCells h.size d n := by
  rw [index_exact]
  have lo := (cell_bounds pos (Nat.le_of_lt inside) n).1
  have le := Nat.mul_le_mul_left n (show 2 ≤ h.size-d+1 by omega)
  omega

end RCompress.LZ
