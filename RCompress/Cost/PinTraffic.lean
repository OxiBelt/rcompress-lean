import RCompress.Cost.PinBudget

namespace RCompress.PhaseCache

/-- Precompute just the reserved words. Each bypass constructs one more. -/
def retained (p k i : Nat) : Bool := i%p < k

def loads (p k n : Nat) :=
  k + (List.range n).countP (fun i => !(retained p k i))

def warm (k : Nat) : Trace := fun _ => List.range k

variable {n p k : Nat}

theorem upfront (cap : k ≤ p) : hits (warm k) p 0 k = k := by
  have eq : served (warm k) p 0 k = List.range k := by
    apply List.filter_eq_self.mpr
    intro i mem
    have small := List.mem_range.mp mem
    simp only [warm,Nat.zero_add,Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le small cap),
      decide_eq_true_eq]
    exact mem
  rw [hits,eq,List.length_range]

theorem later (p k m : Nat) : hits (warm k) p k m = hits (pin k) p k m := by
  simp only [hits,served,pin,warm,Nat.min_eq_right (Nat.le_add_right k _)]
  rfl

theorem account (cap : k ≤ p) (enough : k ≤ n) :
    loads p k n + hits (pin k) p 0 n = n := by
  have a := append (warm k) p 0 k (n-k)
  have b := append (pin k) p 0 k (n-k)
  rw [Nat.add_sub_of_le enough,upfront cap,Nat.zero_add,later] at a
  rw [Nat.add_sub_of_le enough,(legalPin cap).cold cap,Nat.zero_add,Nat.zero_add] at b
  have c := List.length_eq_countP_add_countP (retained p k) (l := List.range n)
  have paired : (List.range n).countP (retained p k) = hits (warm k) p 0 n := by
    simp only [hits,warm,served,List.countP_eq_length_filter,Nat.zero_add,List.mem_range]
    rfl
  rw [paired,a,List.length_range] at c
  simp only [Bool.not_eq_true,Bool.decide_eq_false] at c
  unfold loads
  omega

theorem price (pos : 0 < p) (k n : Nat) :
    loads p (reserve p k n) n + benefit p k n = n := by
  rw [← (best pos k n).2.1]
  apply account <;> unfold reserve need <;> omega

theorem ceiling (pos : 0 < p) (k n : Nat) :
    benefit p k n ≤ n := by
  have := price pos k n;omega

end RCompress.PhaseCache
