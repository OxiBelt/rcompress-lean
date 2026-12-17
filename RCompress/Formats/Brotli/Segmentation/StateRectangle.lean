import RCompress.Formats.Brotli.Segmentation.ExactGranularity

namespace RCompress.Brotli.Segment

namespace Joint

/-- Cartesian product of two sets of transition codes. The complete
    Ferment bitset occupies a contiguous row at each legal Shift code. -/
def box (a b : Nat → Bool) :=
  let row := Graph.gather ((List.range 27).filter b) (fun i => 2^i)
  Graph.gather ((List.range 256).filter a) (fun i => row <<< (27*i))

theorem inBox (a b : Nat → Bool) (c : Nat) :
    (box a b).testBit c ↔
      c < cap ∧ a (c/27) ∧ b (c%27) := by
  simp only [box,Graph.includes,List.mem_filter,List.mem_range,
    Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq,Nat.testBit_two_pow]
  unfold cap
  constructor
  · rintro ⟨i,⟨fit,ha⟩,lo,j,⟨lt,hb⟩,sum⟩
    rw [show c/27 = i by omega,show c%27 = j by omega]
    exact ⟨by omega,ha,hb⟩
  · rintro ⟨hi,ha,hb⟩
    exact ⟨c/27,⟨by omega,ha⟩,by omega,c%27,⟨by omega,hb⟩,by omega⟩

theorem boxAt {x y : Nat} (a b : Nat → Bool) (hx : x < 256) (hy : y < 27) :
    (box a b).testBit (join x y) ↔ a x ∧ b y := by
  rw [inBox,join,Nat.add_mul_div_left _ _ (by decide : 0 < 27),Nat.div_eq_of_lt hy,
    Nat.zero_add,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hy,
    and_iff_right (by unfold cap;omega)]

def interior := box (collision 4) (collision 3)

theorem interiorSize : pop 13 interior = 4872 := by
  decide +kernel

end Joint

end RCompress.Brotli.Segment
