import RCompress.Formats.Brotli.Snapshots.Order.CarryDiscount

namespace RCompress.Brotli.Snapshots.OrderDP

namespace Pages
open Wire

namespace Tail

namespace Prune

namespace Ranges

/-- Count logical table requests, including a request past the end returning zero. -/
def readsAt (len u : Nat) :=
  let q := Page.amount (8*u) len
  if u = 2^u.log2 then q else q+q

def requests (len : Nat) := ((periods len).map (readsAt len)).sum

theorem perUnit {len : Nat} (pos : 0 < len) (u : Nat) :
    readsAt len u + single (budget len) u =
      Page.amount (8*u) len + Page.amount (8*u) len := by
  simp only [readsAt,single,pageCount pos]
  split <;> omega

theorem baseline (len : Nat) :
    requests len + discounts (budget len) = 2*taps len (periods len) := by
  by_cases pos : 0 < len
  · have together := List.map_congr_left (l := periods len)
      (f := fun u => readsAt len u + single (budget len) u)
      (g := fun u => Page.amount (8*u) len + Page.amount (8*u) len)
      (fun u _ => perUnit pos u)
    have eq := congrArg (List.sum (α := Nat)) together
    rw [sum_add,sum_add] at eq
    rw [Nat.two_mul]
    exact eq
  · have empty : len = 0 := by omega
    subst len;rfl

theorem requestFormula (len : Nat) :
    requests len + correction (budget len) = 2*pairs (budget len) (budget len) := by
  have h := baseline len
  rw [total,discountFormula] at h
  omega

theorem range (len : Nat) :
    let m := budget len
    2*pairs m m - Narrow.space m ≤ requests len ∧ requests len ≤ 2*m*Narrow.space m := by
  have h := requestFormula len
  have low := correctionBound (budget len)
  have le := (harmonic (budget len)).2
  dsimp only
  rw [Nat.mul_assoc]
  omega

theorem sharp (k : Nat) : correction (2^k-1) = 0 := by
  have le : Narrow.space (2^k-1) ≤ k := by
    rw [Narrow.space_iff]
    have := Nat.two_pow_pos k
    omega
  apply List.countP_eq_zero.mpr
  intro i hi
  have lt := Nat.lt_of_lt_of_le (List.mem_range.mp hi) le
  simp [Nat.testBit_two_pow_sub_one,lt]

end Ranges

end Prune

end Tail

end Pages

end RCompress.Brotli.Snapshots.OrderDP
