import RCompress.Pipeline.OutputLink
import RCompress.Algorithms.PullGrid

namespace RCompress.Brotli.Rolling.Quota

/-- Nonempty writes of at most q bytes when consuming one bundle. -/
def calls (q : Nat) (n : Nat) := if n = 0 then 0 else Pull.calls n q

variable {q n : Nat}

theorem capacity (pos : 0 < q) (n : Nat) : n ≤ q*calls q n := by
  rw [calls]
  split
  next zero => rw [zero];omega
  next used => exact (Pull.calls_iff (Nat.pos_of_ne_zero used) pos).mp (Nat.le_refl _)

theorem least (pos : 0 < q) (yes : 0 < n) : q*(calls q n-1) < n := by
  apply Nat.lt_of_not_ge
  intro bad
  have := (Pull.calls_iff yes pos).mpr bad
  rw [calls,ite_eq_right (by omega : n ≠ 0)] at this
  have : 0 < Pull.calls n q := Nat.succ_pos _
  omega

theorem many (pos : 0 < q) (more : 2 ≤ calls q n) :
    (q+1)*calls q n ≤ 2*n := by
  have yes : 0 < n := by
    apply Nat.pos_of_ne_zero
    intro z;subst n;simp [calls] at more
  have lower := least pos yes
  rw [Nat.mul_sub,Nat.mul_one] at lower
  have le := Nat.le_mul_of_pos_left (calls q n-2) pos
  have eq : q*(calls q n-2)+2*q = q*calls q n := by
    rw [Nat.mul_comm 2,← Nat.mul_add,Nat.sub_add_cancel more]
  rw [Nat.succ_mul];omega

theorem last (pos : 0 < q) (n : Nat) :
    (q+1)*calls q n ≤ 2*n + (q-1) := by
  by_cases small : calls q n ≤ 1
  · by_cases zero : n = 0
    · simp [zero,calls]
    have := Nat.mul_le_mul_left (q+1) small
    rw [Nat.mul_one] at this;omega
  · have := many pos (by omega : 2 ≤ calls q n);omega

theorem middle (pos : 0 < q) (big : q ≤ n) :
    (q+1)*calls q n ≤ 2*n := by
  by_cases small : calls q n ≤ 1
  · have := Nat.mul_le_mul_left (q+1) small
    rw [Nat.mul_one] at this;omega
  · exact many pos (by omega)

theorem sharp (pos : 0 < q) :
    (q+1)*calls q (q+1) = 2*(q+1) ∧ (q+1)*calls q 1 = 2*1+(q-1) := by
  simp [calls,Pull.calls,Nat.div_self pos];omega

theorem decreaseCount (pos : 0 < q) (live : 0 < n) :
    calls q n = calls q (n-min q n) + 1 := by
  by_cases off : n ≤ q
  · simp [calls,Pull.calls,Nat.min_eq_right off,Nat.ne_of_gt live,
      Nat.div_eq_of_lt (by omega : n-1 < q)]
  · rw [Nat.min_eq_left (by omega : q ≤ n),calls,calls,
      ite_eq_right (by omega : n ≠ 0),ite_eq_right (by omega : n-q ≠ 0),
      Pull.calls,Pull.calls,Nat.div_eq_sub_div pos (by omega : q ≤ n-1),
      show n-1-q = n-q-1 by omega]

def writes (q : Nat) (x : Bundle) (off : Nat) : Nat :=
  if _go : off < x.size ∧ 0 < q then
    writes q x (off+(x.pull off q).size)+1
  else 0
termination_by x.size-off
decreasing_by have := (Bundle.progress _go.1 _go.2).1;omega

theorem count (pos : 0 < q) (x : Bundle) (off : Nat) :
    writes q x off = calls q (x.size-off) := by
  rw [writes];split
  next live =>
    rw [count pos,decreaseCount pos (by omega : 0 < x.size-off)]
    rw [Bundle.bounded (by omega : off ≤ x.size),Nat.sub_sub]
  next stop => simp [calls,Nat.sub_eq_zero_of_le (by omega : x.size ≤ off)]
termination_by x.size-off
decreasing_by
  have := (Bundle.progress (by omega : off < x.size) pos).1
  omega

end RCompress.Brotli.Rolling.Quota
