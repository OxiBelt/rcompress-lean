import RCompress.Cost.SlackPass
import RCompress.Prefix.Saturation

namespace RCompress.PrefixCode.Bid
open Dual

variable {xs ls : List Nat} {k b room : Nat} {v : Assignment}

theorem lower_bound (b : Nat) (cap : ∀ d ∈ ls, d ≤ k) :
    ls.length * slots b k ≤ PM.area b ls := by
  induction ls with
  | nil => simp [PM.area]
  | cons d ds ih =>
    obtain ⟨small,all⟩ := List.forall_mem_cons.mp cap
    rw [List.length_cons,Nat.succ_mul,Nat.add_comm,PM.area_cons]
    exact Nat.add_le_add (Dual.mono b small) (ih all)

theorem no_room (positive : 0 < b) (many : 2 ≤ ls.length)
    (full : PM.area b ls + room = 2^b)
    (locked : ∀ d ∈ ls, 1 < d → room < slots b d) :
    room = 0 := by
  obtain ⟨top,maxValue⟩ := Option.ne_none_iff_exists'.mp
    (show ls.max? ≠ none from fun eq =>
      by rw [List.max?_eq_none_iff.mp eq] at many;contradiction)
  obtain ⟨mem,high⟩ := List.max?_eq_some_iff.mp maxValue
  by_cases small : top ≤ 1
  · have low := lower_bound (k := 1) b (fun d h => Nat.le_trans (high d h) small)
    have le := Nat.mul_le_mul_right (slots b 1) many
    have double : slots b 0 = slots b 1 * 2 := twice positive
    have total : slots b 0 = 2^b := by simp [slots]
    omega
  · have divides : slots b top ∣ room := by
      have h := Nat.dvd_sub (Nat.pow_dvd_pow 2 (show b-top ≤ b by omega))
        (PM.area_divisible b high)
      rwa [show 2^b-PM.area b ls = room by omega] at h
    have lt := locked top mem (by omega)
    exact Nat.eq_zero_of_not_pos (fun pos => Nat.not_lt_of_le (Nat.le_of_dvd pos divides) lt)

theorem Pass.full (ok : Pass b xs ls room v) (positive : 0 < b) (many : 2 ≤ xs.length)
    (budget : PM.area b ls + room = 2^b) : v.gap = 0 :=
  no_room positive (by rw [ok.size];exact many) (ok.consumed.trans budget) ok.tight

end RCompress.PrefixCode.Bid
