import RCompress.Cost.MixedPrefix

namespace RCompress.PrefixCode.Bid
open Dual

/-- Spend the largest affordable number of extra slots on this leaf. -/
def fillOne (b d room : Nat) := max 1 (b-(slots b d+room).log2)

def left (b d room : Nat) := slots b d+room-slots b (fillOne b d room)

def fill (b : Nat) : List Nat → Nat → Assignment
  | [],room => ⟨[],room⟩
  | d::ds,room =>
    let tail := fill b ds (left b d room)
    ⟨fillOne b d room :: tail.depths,tail.gap⟩

variable {b d room : Nat}

theorem enough_slots (b d room : Nat) :
    b-d ≤ (slots b d + room).log2 := by
  have pos : 0 < slots b d := Nat.two_pow_pos _
  exact (Nat.le_log2 (by omega)).mpr (Nat.le_add_right _ _)

theorem shorten (live : 0 < d) (b room : Nat) :
    1 ≤ fillOne b d room ∧ fillOne b d room ≤ d := by
  have := enough_slots b d room
  unfold fillOne;omega

theorem paid (b d room : Nat) :
    slots b (fillOne b d room) ≤ slots b d + room := by
  have pos : 0 < slots b d := Nat.two_pow_pos _
  exact (Nat.le_log2 (by omega)).mp (by unfold fillOne;omega)

theorem residual (b d room : Nat) :
    slots b (fillOne b d room) + left b d room = slots b d+room :=
  Nat.add_sub_of_le (paid ..)

theorem reduced (live : 0 < d) (b room : Nat) : left b d room ≤ room := by
  have := Dual.mono b (shorten live b room).2
  unfold left;omega

theorem cannot (deep : 1 < fillOne b d room) :
    left b d room < slots b (fillOne b d room) := by
  have next := Nat.lt_log2_self (n := slots b d + room)
  have eq : (slots b d + room).log2 = b - fillOne b d room := by unfold fillOne at *;omega
  rw [eq,Nat.pow_succ] at next
  have := Nat.two_pow_pos (b-fillOne b d room)
  unfold left slots;unfold slots at next;omega

end RCompress.PrefixCode.Bid
