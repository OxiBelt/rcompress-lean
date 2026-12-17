import RCompress.Formats.Brotli.Snapshots.Order.PowerDiscounts

namespace RCompress.Brotli.Snapshots.OrderDP

namespace Pages
open Wire

namespace Tail

namespace Prune

namespace Ranges

def zeros (m k : Nat) := (List.range k).countP (fun d => !m.testBit d)
def correction (m : Nat) := zeros m (Narrow.space m)

theorem more (m k : Nat) : zeros m (k+1) =
    zeros m k + if (!m.testBit k) then 1 else 0 := by
  simp only [zeros,List.range_succ,List.countP_append,List.countP_cons,List.countP_nil,Nat.zero_add]

theorem digit (m k : Nat) :
    m/2^k+1+2*(m/2^(k+1)) =
      2*(m/2^k)+(if (!m.testBit k) then 1 else 0) := by
  rw [Nat.pow_succ,←Nat.div_div_eq_div_mul,Nat.testBit_eq_decide_div_mod_eq]
  by_cases one : m/2^k % 2 = 1
  · simp [one];omega
  · simp [one];omega

theorem telescopes (m k : Nat) :
    powers m k + 2*(m/2^k) = 2*m+zeros m k := by
  induction k with
  | zero => simp [powers,zeros]
  | succ k ih =>
    have next : powers m (k+1) = powers m k + (m/2^k+1) := by
      rw [powers,powers,List.range_succ,List.map_append,List.sum_append,List.map_singleton,
        List.sum_singleton]
    have h := digit m k
    rw [next,more]
    omega

theorem discountFormula (m : Nat) : discounts m = 2*m + correction m := by
  have h := telescopes m (Narrow.space m)
  have top := Narrow.space_iff.mp (Nat.le_refl (Narrow.space m))
  rw [Nat.div_eq_of_lt top,Nat.mul_zero,Nat.add_zero] at h
  exact (singleSum m).trans h

theorem correctionBound (m : Nat) : correction m ≤ Narrow.space m :=
  Nat.le_trans List.countP_le_length (Nat.le_of_eq List.length_range)

end Ranges

end Prune

end Tail

end Pages

end RCompress.Brotli.Snapshots.OrderDP
