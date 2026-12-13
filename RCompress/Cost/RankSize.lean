import RCompress.Algorithms.RankDomain
import RCompress.Cost.PivotWords

namespace RCompress.CRC.Pivot

variable {p : Plan} {d r : Nat}

def column (width count r : Nat) := count/width + if r < count%width then 1 else 0

theorem column_eq (live : r < d) (n i : Nat) :
    i < column d n r ↔ d*i+r < n := by
  have total := Nat.mod_add_div n d
  have rem := Nat.mod_lt n (show 0 < d by omega)
  unfold column
  rcases Nat.lt_trichotomy i (n/d) with lt|eq|gt
  · have := Nat.mul_le_mul_left d (Nat.succ_le_of_lt lt)
    rw [Nat.mul_succ] at this;split <;> omega
  · subst i;split <;> omega
  · have := Nat.mul_le_mul_left d (Nat.succ_le_of_lt gt)
    rw [Nat.mul_succ] at this;split <;> omega

theorem howMany (all : p.first = 0) (live : r < d) :
    (p.row d r).count = column d (seats p d) r := by
  have eq : ∀ i, i < (p.row d r).count ↔ i < column d (seats p d) r :=
    fun i => (rank all live i).trans (column_eq live _ _).symm
  have := eq (p.row d r).count
  have := eq (column d (seats p d) r)
  omega

theorem colSum (d m k : Nat) :
    ((List.range k).map (column d m)).sum = k*(m/d) + min k (m%d) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [List.range_succ,List.map_append,List.sum_append,List.map_singleton,List.sum_singleton,
      ih,Nat.succ_mul]
    unfold column
    split <;> omega

theorem reshape (all : p.first = 0) (d : Nat) :
    ((List.range d).map (fun r => (p.row d r).count)).sum = seats p d := by
  by_cases zero : d = 0
  · subst d;simp [seats]
  · rw [List.map_congr_left (g := column d (seats p d))
      (fun _ mem => howMany all (List.mem_range.mp mem)),colSum,
      Nat.min_eq_right (Nat.le_of_lt (Nat.mod_lt _ (show 0 < d by omega))),
      Nat.add_comm,Nat.mod_add_div]

theorem total (all : p.first = 0) :
    ((List.range (extent p+1)).map (seats p)).sum = quote p := by
  simp only [quote,bill,reshape all]

end RCompress.CRC.Pivot
