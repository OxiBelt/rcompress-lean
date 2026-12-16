import RCompress.Formats.Brotli.Scalars.MaskAlgebra

namespace RCompress.Brotli.Scalars

namespace Mask

def shiftNeeded (xs ys : Bytes) :=
  ((image ys).value+modulus xs-(image xs).value)%modulus xs

def check (xs ys : Bytes) :=
  if (image xs).shape = (image ys).shape
  then select (modulus xs) (shiftNeeded xs ys) else reject

theorem scalar (p : Parameter) (xs ys : Bytes) :
    (check xs ys).Allows p ↔ move (displacement p) xs = ys := by
  rw [check,exact,Changes]
  split
  next same =>
    have mod : modulus xs = modulus ys := congrArg Fixed.modulus same
    have y : (image ys).value < modulus xs := by rw [mod];exact digitRange _
    have small : shiftNeeded xs ys < modulus xs := Nat.mod_lt _ (positive _)
    rw [selected (options _) small,and_iff_right same.symm,eq_comm (a := (image ys).value),
      subtract (digitRange xs) y]
    rfl
  next ne => simp [bottom,Ne.symm ne]

theorem pass (xs : Bytes) : (check xs xs).Allows 0 := by
  rw [scalar,show displacement 0 = 0 by rfl,trivialMove]

theorem agrees {xs ys : Bytes} (h : check xs ys ≠ reject) :
    xs.length = ys.length ∧ Scalars.width xs = Scalars.width ys := by
  obtain ⟨p,hit⟩ := (represents _).mp h
  have eq := (scalar p xs ys).mp hit
  subst ys
  exact ⟨(extent ..).symm,(stable ..).symm⟩

end Mask

end RCompress.Brotli.Scalars
