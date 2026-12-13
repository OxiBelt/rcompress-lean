import RCompress.Spec.RunEnvelope

namespace RCompress.Brotli.Run

/-- Nonnegative integer prices, including zero-bit singleton books. -/
def price (r n m direct chain k : Nat) :=
  direct * literals r n m k + chain*k

def options (r n m : Nat) :=
  let last := levels r (n-m)
  [0,last-1,last]

variable {r k m n i : Nat}

theorem convex (hr : 2 ≤ r) (k : Nat) :
    2*capacity r (k+1) ≤ capacity r k + capacity r (k+2) := by
  cases k with
  | zero =>
    rw [capacity.eq_2 r 1,first,capacity.eq_1,Nat.add_sub_cancel]
    have := Nat.mul_le_mul_right r hr
    omega
  | succ k =>
    change 2*capacity r (k+2) ≤ capacity r (k+1) + capacity r (k+3)
    have low : capacity r (k+1)+(r+2) ≤ capacity r (k+2) := step hr (k+1)
    have big := ge r (k := k+1) (Nat.zero_lt_succ k)
    have gain : capacity r (k+2) - 2 = (capacity r (k+1)-2) +
        (capacity r (k+2)-capacity r (k+1)) := by omega
    have firstStep : capacity r (k+2) = r*(capacity r (k+1)-2)+r+2 := capacity.eq_2 r (k+1)
    have lastStep : capacity r (k+3) = r*(capacity r (k+2)-2)+r+2 := capacity.eq_2 r (k+2)
    rw [gain,Nat.mul_add] at lastStep
    have := Nat.le_mul_of_pos_left (capacity r (k+2)-capacity r (k+1)) (by omega : 0 < r)
    omega

theorem unsaturated (hr : 2 ≤ r) (before : k < levels r (n-m)) :
    literals r n m k = n-capacity r k ∧ capacity r k ≤ n := by
  have large : 3 ≤ n-m := by
    by_cases short : n-m < 3
    · rw [levels,ite_eq_left short] at before;omega
    · omega
  have strict := mt (level_iff hr large).mpr (Nat.not_le_of_lt before)
  rw [literals,repeats,ite_eq_right (by omega),Nat.min_eq_right (by omega)]
  exact ⟨rfl,by omega⟩

theorem concave (hr : 2 ≤ r) (direct chain : Nat) (before : k+2 < levels r (n-m)) :
    price r n m direct chain k + price r n m direct chain (k+2) ≤
      2*price r n m direct chain (k+1) := by
  have a := unsaturated hr (by omega : k < levels r (n-m))
  have b := unsaturated hr (by omega : k+1 < levels r (n-m))
  have c := unsaturated hr before
  have coeff := convex hr k
  have sizes : literals r n m k + literals r n m (k+2) ≤
      literals r n m (k+1) + literals r n m (k+1) := by omega
  have costs := Nat.mul_le_mul_left direct sizes
  rw [Nat.mul_add,Nat.mul_add] at costs
  simp only [price,Nat.mul_add,Nat.mul_one,Nat.mul_two]
  omega

theorem falling {g : Nat → Nat} (curve : ∀ j, j+2 ≤ n → g j + g (j+2) ≤ 2*g (j+1))
    (under : k < n) (loss : g k < g 0) : g (k+1) ≤ g k := by
  induction k with
  | zero => omega
  | succ k ih =>
    change g (k+2) ≤ g (k+1)
    have step := curve k (by omega)
    by_cases earlier : g k < g 0
    · have := ih (by omega) earlier;omega
    · omega

theorem endpoint {g : Nat → Nat} (curve : ∀ j, j+2 ≤ n → g j + g (j+2) ≤ 2*g (j+1))
    (cap : k ≤ n) : min (g 0) (g n) ≤ g k := by
  induction n with
  | zero => rw [show k = 0 by omega];simp
  | succ n ih =>
    by_cases last : k = n+1
    · rw [last];exact Nat.min_le_right ..
    have prev := ih (fun j le => curve j (by omega)) (by omega)
    by_cases high : g 0 ≤ g k
    · omega
    have drop := falling curve (Nat.lt_succ_self n) (by omega)
    omega

theorem corners (hr : 2 ≤ r) (direct chain : Nat) (cap : k ≤ levels r (n-m)) :
    ∃ j ∈ options r n m,
      price r n m direct chain j ≤ price r n m direct chain k := by
  let g := price r n m direct chain
  let last := levels r (n-m)
  by_cases final : k = last
  · exact ⟨k,by simp [options,final,last],Nat.le_refl _⟩
  have early : k < last := Nat.lt_of_le_of_ne cap final
  have curve (j) (h : j+2 ≤ last-1) : g j + g (j+2) ≤ 2*g (j+1) :=
    concave hr direct chain (by change j+2 < last;omega)
  have enough := endpoint curve (show k ≤ last-1 by omega)
  by_cases zero : g 0 ≤ g k
  · exact ⟨0,by simp [options],zero⟩
  · exact ⟨last-1,by simp [options,last],show g (last-1) ≤ g k by omega⟩

end RCompress.Brotli.Run
