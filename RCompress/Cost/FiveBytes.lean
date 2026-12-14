import RCompress.Cost.ExactPayload

namespace RCompress.PrefixCode.Threshold.Slice.Packed
open Wire

def safe (B : Nat) :=
  (List.range 8).all fun j =>
    (List.range (ceiling j-1)).all fun h =>
      let d := lineWidth B j (h+2)
      (List.range (min 8 (span B j (h+2)))).all fun i =>
        IndexBits.needed (d*i) d ≤ 5

set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8000 in
theorem certificates : safe 254 = true ∧ safe 127 = true := by
  decide +kernel

theorem period (start d i : Nat) :
    IndexBits.needed (8*start + d*i) d = IndexBits.needed (d*(i%8)) d := by
  have inv : (8*start + d*i)%8 = (d*(i%8))%8 := by
    rw [Nat.add_comm,Nat.add_mul_mod_self_left,Nat.mul_mod_mod]
  rw [IndexBits.needed,IndexBits.needed,inv]

variable {B w j x i : Nat}

theorem five (cap : Covers B w) (cert : safe B = true)
    (early : j < 8) (le : 2 ≤ x) (hi : x ≤ ceiling j) (live : i < span B j x) (start : Nat) :
    let s := bandOf (band (Cache.build 10) B w j x)
    IndexBits.needed (8*start+s.stride*i) s.stride ≤ 5 := by
  have a := List.all_eq_true.mp cert j (List.mem_range.mpr early)
  have b := List.all_eq_true.mp a (x-2) (List.mem_range.mpr (by omega))
  dsimp only at b
  rw [show x-2+2 = x by omega] at b
  have room : i%8 < min 8 (span B j x) := Nat.lt_min.mpr
    ⟨Nat.mod_lt _ (by decide),Nat.lt_of_le_of_lt (Nat.mod_le ..) live⟩
  have fact := List.all_eq_true.mp b (i%8) (List.mem_range.mpr room)
  dsimp only [bandOf,Narrow.compress]
  rw [period,line_exact cap early (by omega) hi]
  exact of_decide_eq_true fact

/- Full case, width 34 at slot zero. Direct case, width 29
    at slot one with five low bits occupied by its predecessor. -/
set_option maxHeartbeats 2000000 in
set_option maxRecDepth 8000 in
theorem sharp :
    0 < span 254 1 4 ∧ lineWidth 254 1 4 = 34 ∧
    IndexBits.needed 0 (lineWidth 254 1 4) = 5 ∧
    1 < span 127 2 6 ∧ lineWidth 127 2 6 = 29 ∧
    IndexBits.needed (lineWidth 127 2 6) (lineWidth 127 2 6) = 5 := by
  decide +kernel

end RCompress.PrefixCode.Threshold.Slice.Packed
