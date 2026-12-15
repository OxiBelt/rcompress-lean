import RCompress.Formats.Container.TileExact

namespace RCompress.Container.Tiles.Density

def inner (n : Nat) := (10922590971060278126*n-11439510227831060760)/2^64

def outer (n : Nat) := 11554711038801587723*n+inner n-742732296598870393

def shifted (n : Nat) := if n < 4 then 0 else outer n / 2^64

theorem dyadic {n : Nat} (ok : n < 2^63) : shifted n = fast n := by
  unfold shifted fast
  split
  · rfl
  · unfold outer inner
    omega

theorem inner_bound {n : Nat} (ok : n < 2^63) (live : 4 ≤ n) :
    11439510227831060760 ≤ 10922590971060278126*n ∧
      10922590971060278126*n < 2^127 ∧ inner n < 2^63 := by
  unfold inner
  omega

theorem outer_bound {n : Nat} (ok : n < 2^63) (live : 4 ≤ n) :
    11554711038801587723*n < 2^127 ∧
      742732296598870393 ≤ 11554711038801587723*n+inner n ∧
      11554711038801587723*n+inner n < 2^127 ∧ outer n / 2^64 < 2^63 := by
  have := inner_bound ok live
  unfold outer
  omega

end RCompress.Container.Tiles.Density

namespace RCompress.Container.Tiles.Density

def wide (a x : BitVec 64) := a.setWidth 128 * x.setWidth 128

theorem whole (a x : BitVec 64) : (wide a x).toNat = a.toNat*x.toNat := by
  have big : 2^64 < 2^128 := by decide
  rw [wide,BitVec.toNat_mul,BitVec.toNat_setWidth,BitVec.toNat_setWidth,
    Nat.mod_eq_of_lt (Nat.lt_trans a.isLt big),Nat.mod_eq_of_lt (Nat.lt_trans x.isLt big)]
  apply Nat.mod_eq_of_lt
  exact Nat.lt_of_le_of_lt (Nat.mul_le_mul (Nat.le_of_lt a.isLt) (Nat.le_refl x.toNat))
    (Nat.mul_lt_mul_of_pos_left x.isLt (Nat.two_pow_pos 64))

def lowProduct (x : BitVec 64) := wide 10922590971060278126 x
def highProduct (x : BitVec 64) := wide 11554711038801587723 x

def carry (x : BitVec 64) := (lowProduct x - 11439510227831060760#128) >>> 64
def merged (x : BitVec 64) := highProduct x + carry x
def result (x : BitVec 64) :=
  ((merged x - 742732296598870393#128) >>> 64).setWidth 64

def shifts (x : BitVec 64) : Option (BitVec 64) :=
  if x < 9223372036854775808#64 then some (if x < 4 then 0 else result x)
  else none

variable {x : BitVec 64}

theorem inner_eq (ok : x.toNat < 2^63) (live : 4 ≤ x.toNat) :
    (carry x).toNat = inner x.toNat := by
  have le : (11439510227831060760#128) ≤ lowProduct x := by
    rw [BitVec.le_def,lowProduct,whole]
    exact (inner_bound ok live).1
  rw [carry,BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow,
    BitVec.toNat_sub_of_le le,lowProduct,whole]
  rfl

theorem merged_eq (ok : x.toNat < 2^63) (live : 4 ≤ x.toNat) :
    (merged x).toNat = 11554711038801587723*x.toNat+inner x.toNat := by
  rw [merged,BitVec.toNat_add,highProduct,whole,inner_eq ok live]
  exact Nat.mod_eq_of_lt (Nat.lt_trans (outer_bound ok live).2.2.1 (by decide : 2^127 < 2^128))

theorem result_eq (ok : x.toNat < 2^63) (live : 4 ≤ x.toNat) :
    (result x).toNat = outer x.toNat / 2^64 := by
  have le : 742732296598870393#128 ≤ merged x := by
    rw [BitVec.le_def,merged_eq ok live]
    exact (outer_bound ok live).2.1
  rw [result,BitVec.toNat_setWidth,BitVec.toNat_ushiftRight,
    BitVec.toNat_sub_of_le le,merged_eq ok live,Nat.shiftRight_eq_div_pow]
  exact Nat.mod_eq_of_lt (Nat.lt_trans (outer_bound ok live).2.2.2 (by decide : 2^63 < 2^64))

theorem shift_eq (x : BitVec 64) :
    (shifts x).map BitVec.toNat =
      if x.toNat < 2^63 then some (width x.toNat) else none := by
  simp only [shifts,BitVec.lt_def]
  change Option.map _ (if x.toNat < 2^63 then some (if x.toNat < 4 then _ else _) else _) = _
  split
  next hi =>
    rw [formula hi,← dyadic hi,shifted]
    split
    · rfl
    next lo => rw [Option.map_some,result_eq hi (Nat.le_of_not_gt lo)]
  next => rfl

end RCompress.Container.Tiles.Density
