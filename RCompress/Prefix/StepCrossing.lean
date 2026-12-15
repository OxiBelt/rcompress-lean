import RCompress.Prefix.PriceInterval

namespace RCompress.PrefixCode.Bid
open Dual

variable {b p f : Nat}

theorem crossing (positive : 0 < b) (live : 0 < f)
    (different : choose b p f ≠ choose b (p+1) f) :
    choose b (p+1) f = choose b p f + 1 ∧ atLevel f (choose b (p+1) f) = p+1 := by
  let d := choose b p f
  let e := choose b (p+1) f
  have low : 1 ≤ d := (bounds positive p f).1
  have hi : e ≤ b := (bounds positive (p+1) f).2
  have more : d < e := Nat.lt_of_le_of_ne (mono live (Nat.le_succ _) b) different
  have under := (selected (b := b) (p := p+1) live (by omega : 2 ≤ e)).mp (Nat.le_refl _)
  have greater : p < atLevel f (d+1) := next live (Nat.lt_of_lt_of_le more hi)
  have cap : e ≤ d+1 := by
    apply Nat.le_of_not_gt
    intro gap
    have span : 2^(d+1) < 2^e := Nat.pow_lt_pow_right (by decide) gap
    have pay : atLevel f (d+1) < atLevel f e := Nat.mul_lt_mul_of_pos_right span live
    omega
  have eq : e = d+1 := by omega
  rw [← eq] at greater
  exact ⟨eq,Nat.le_antisymm under.2 greater⟩

def rebate (b p f : Nat) := slots b (choose b p f) - slots b (choose b (p+1) f)

theorem equality (b : Nat) (live : 0 < f) (p : Nat) :
    slots b (choose b (p+1) f) + rebate b p f = slots b (choose b p f) :=
  Nat.add_sub_of_le (Dual.mono b (mono live (Nat.le_succ _) b))

theorem value (positive : 0 < b) (live : 0 < f) (moved : 0 < rebate b p f) :
    (p+1)*rebate b p f = 2^b*f := by
  have ne : choose b p f ≠ choose b (p+1) f := by
    intro eq
    rw [rebate,eq,Nat.sub_self] at moved
    contradiction
  obtain ⟨eq,threshold⟩ := crossing positive live ne
  have limit := (bounds positive (p+1) f).2
  have double := twice (by omega : choose b p f < b)
  rw [← eq] at double
  have price := scale limit f
  rw [threshold] at price
  have diff : rebate b p f = slots b (choose b (p+1) f) := by unfold rebate;omega
  rw [diff,price]

end RCompress.PrefixCode.Bid
