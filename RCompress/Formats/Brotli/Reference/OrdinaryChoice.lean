import RCompress.Formats.Brotli.Reference.ShortIndices

namespace RCompress.Brotli.Singleton
open Wire Encode

abbrev Pick := ConfigId × Index

def numericPick (l : Bool) (c : ConfigId) (d : Nat) : Pick :=
  (c,numeric (params l c) d)

def ordinary (d : Nat) : Pick :=
  if d ≤ 16 then (start,recent d)
  else if d ≤ 48 then numericPick false medium d
  else if d ≤ 536870992 then numericPick false long d
  else numericPick false last d

theorem longReach (w : Nat) : reach (params false long) w = 2^(w+5)+80 := by
  have four := Nat.pow_le_pow_right (by decide : 0 < 2) (show 2 ≤ w+2 by omega)
  change 112+(2^(w+2)-4)*8 = _
  rw [show w+5 = w+2+3 by omega,Nat.pow_add _ _ 3]
  omega

theorem standard (d : Nat) (low : 0 < d) (hi : d ≤ ordinaryMax) :
    legal false (ordinary d).1 (ordinary d).2 d ∧
    fee false (ordinary d).1 (ordinary d).2 ≤ 34 := by
  rw [ordinary]
  split
  next near =>
    obtain ⟨valid,charge⟩ := initial low near
    exact ⟨valid,Nat.le_trans (Nat.le_of_eq charge) (by decide)⟩
  split
  next mid =>
    obtain ⟨valid,charge⟩ := direct low mid
    exact ⟨valid,Nat.le_trans charge (by decide)⟩
  split
  next limit =>
    have h := eligible (large := false) (c := long) (k := 24) low limit (by decide +kernel)
    exact ⟨h.1,Nat.le_trans h.2 (by decide +kernel)⟩
  next => exact eligible (c := last) (large := false) (k := 24) low hi (by decide +kernel)

end RCompress.Brotli.Singleton
