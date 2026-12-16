import RCompress.Formats.Brotli.Scalars.StateCode

namespace RCompress.Brotli.Scalars

namespace Mask

def before : Mask → Bytes
  | reject | any => [128]
  | low7 _ => assemble .seven 0
  | low11 _ => assemble (.eleven 0) 0
  | only _ => assemble (.sixteen 0 0) 0

def after : Mask → Bytes
  | reject => [129]
  | any => [128]
  | low7 x => assemble .seven x.val
  | low11 x => assemble (.eleven 0) x.val
  | only x => assemble (.sixteen 0 0) x.val

theorem field {s : Fixed} (ok : Legal s) {n : Nat} (lt : n < s.modulus) :
    check (assemble s 0) (assemble s n) = select s.modulus n := by
  have x := fields ok 0
  have y := fields ok n
  rw [Nat.zero_mod] at x
  rw [Nat.mod_eq_of_lt lt] at y
  simp only [check,shiftNeeded,modulus,x,y,↓reduceIte,Nat.sub_zero,Nat.add_mod_right,
    Nat.mod_eq_of_lt lt]

theorem covers (a : Mask) : check a.before a.after = a := by
  cases a with
  | reject | any => decide +kernel
  | low7 k =>
    rw [before,after,field (by trivial) (show k.val < 128 from k.isLt)]
    have active : Allowed 128 k.val := .inl (by decide)
    simp [Fixed.modulus,select,active,Nat.mod_eq_of_lt k.isLt]
  | low11 k =>
    rw [before,after,field (by simp [Legal]) (show k.val < 2048 from k.isLt)]
    have active : Allowed 2048 k.val := .inl (by decide)
    simp [Fixed.modulus,select,active,Nat.mod_eq_of_lt k.isLt]
  | only k =>
    rw [before,after,field (by simp [Legal]) (show k.val < 65536 from k.isLt)]
    have active : Allowed 65536 k.val := .inl (by decide)
    simp [Fixed.modulus,select,active,Nat.mod_eq_of_lt k.isLt]

theorem fullSize (a : Mask) :
    a.before ≠ [] ∧ a.before.length = Scalars.width a.before ∧
    a.before.length = a.after.length ∧ a.before.length ≤ 3 := by
  cases a <;> simp [before,after,assemble] <;> decide +kernel

end Mask

end RCompress.Brotli.Scalars
