import RCompress.Cost.RankSize

namespace RCompress.CRC.Pivot

theorem room (p : Plan) (d : Nat) :
    seats p d ≤ p.limit+1-d := by
  let x := p.limit+1-d*(p.forward+1)
  let w := d*span p
  have le : d ≤ w := by simpa [w] using Nat.mul_le_mul_left d (spanOne p)
  have sum := Nat.mod_add_div x w
  have cmp := Nat.mul_le_mul_right (x/w) le
  have short : x ≤ p.limit+1-d := by unfold x;rw [Nat.mul_succ];omega
  change d*(x/w)+min d (x%w) ≤ _
  omega

def directory (p : Plan) (n : Nat) := ((List.range n).map (seats p)).sum

theorem dirLe (p : Plan) {i j : Nat} (le : i ≤ j) :
    directory p i ≤ directory p j := by
  unfold directory
  have eq := List.range_add (n := i) (m := j-i)
  rw [Nat.add_sub_of_le le] at eq
  rw [eq,List.map_append,List.sum_append]
  omega

theorem triangle (p : Plan) (n : Nat) (h : n ≤ p.limit) :
    2*directory p (n+1)+n*(n+1) ≤ 2*n*(p.limit+1) := by
  induction n with
  | zero => simp [directory,seats]
  | succ n ih =>
    have prev := ih (by omega)
    have edge := room p (n+1)
    have inc : directory p (n+1+1) = directory p (n+1)+seats p (n+1) := by
      simp [directory,List.range_succ,Nat.add_assoc]
    rw [inc,Nat.succ_mul n (n+1+1),Nat.mul_succ n (n+1),
      Nat.mul_succ 2 n,Nat.add_mul]
    omega

theorem smallDir {p : Plan} (n : Nat) (le : n ≤ p.limit+1) (limit : p.limit ≤ 258) :
    directory p n < 2^16 := by
  have h := triangle p p.limit (Nat.le_refl _)
  have right : p.limit*(p.limit+1) ≤ 258*259 := Nat.mul_le_mul limit (by omega)
  have := dirLe p le
  rw [Nat.mul_assoc] at h
  omega

theorem extent_le (p : Plan) : extent p ≤ p.limit := Nat.div_le_self ..

end RCompress.CRC.Pivot
