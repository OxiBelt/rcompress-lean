import RCompress.Formats.Container.TilePlane

namespace RCompress.Container.Tiles.Density

/-- Integer arithmetic for all extents below 2^63. -/
def fast (n : Nat) :=
  if n < 4 then 0 else
    (6557026941221840936*n - 421483121694705298) / 10468093703335306837

theorem rounded {n w : Nat} (active : 4 ≤ n) (small : n < 2^63)
    (cert : Plane stride lowerRate upperRate biasLo biasHi n w) : w = fast n := by
  rw [fast,ite_eq_right (Nat.not_lt_of_ge active)]
  obtain ⟨low,high⟩ := cert
  unfold stride lowerRate upperRate biasLo biasHi at *
  omega

end RCompress.Container.Tiles.Density

namespace RCompress.Container.Tiles.Density

def checks (n : Nat) :=
  decide (count n ≤ 2^(fast n) ∧ (fast n = 0 ∨ 2^(fast n-1) < count n))

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1800000 in
theorem short : (List.range 463).all checks = true := by decide +kernel

theorem formula {n : Nat} (small : n < 2^63) : width n = fast n := by
  by_cases tiny : n < 463
  · have h := List.all_eq_true.mp short n (List.mem_range.mpr tiny)
    rw [checks,decide_eq_true_eq,capacity,← Nat.not_le,capacity] at h
    omega
  exact rounded (by omega) small (plane (by omega))

theorem minimum_fast (p : Policy) (s : Brotli.Standard) {n w : Nat} (ok : Room n) :
    Sufficient p s n (2^w) ↔ fast n ≤ w := by
  rw [minimum p s ok,capacity,formula (by have := ok.cap;omega)]

theorem fits {n : Nat} (small : n < 2^63) (active : 4 ≤ n) :
    421483121694705298 ≤ 6557026941221840936*n ∧
    6557026941221840936*n < 2^126 ∧ fast n < 2^63 := by
  rw [fast,ite_eq_right (Nat.not_lt_of_ge active)]
  omega

end RCompress.Container.Tiles.Density

namespace RCompress.Container.Tiles.Density

def word (x : BitVec 64) : Option (BitVec 64) :=
  if x < 9223372036854775808#64 then
    if x < 4 then some 0
    else
      let num := 6557026941221840936#128 * x.setWidth 128 - 421483121694705298#128
      some ((num / 10468093703335306837#128).setWidth 64)
  else none

theorem word_eq (x : BitVec 64) :
    (word x).map BitVec.toNat =
      if x.toNat < 2^63 then some (width x.toNat) else none := by
  simp only [word,BitVec.lt_def]
  change (Option.map _ (if x.toNat < 2^63 then if x.toNat < 4 then _ else _ else _)) = _
  split
  next small =>
    rw [formula small]
    split
    next tiny => rw [fast,ite_eq_left tiny];rfl
    next large =>
      obtain ⟨enough,top,out⟩ := fits small (Nat.le_of_not_gt large)
      have old : x.toNat < 2^128 := by omega
      have mul : (6557026941221840936#128 * x.setWidth 128).toNat =
          6557026941221840936*x.toNat := by
        rw [BitVec.toNat_mul,BitVec.toNat_setWidth,Nat.mod_eq_of_lt old]
        exact Nat.mod_eq_of_lt (by change 6557026941221840936*x.toNat < 2^128;omega)
      have le : 421483121694705298#128 ≤ 6557026941221840936#128 * x.setWidth 128 := by
        rw [BitVec.le_def,mul];exact enough
      rw [Option.map_some,BitVec.toNat_setWidth,BitVec.toNat_udiv,BitVec.toNat_sub_of_le le,mul]
      rw [fast,ite_eq_right large] at out ⊢
      exact congrArg some (Nat.mod_eq_of_lt (Nat.lt_trans out (by decide : 2^63 < 2^64)))
  next => rfl

end RCompress.Container.Tiles.Density
