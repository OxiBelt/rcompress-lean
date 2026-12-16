import RCompress.Formats.Zstd.Joint.ResidualSpace

namespace RCompress.Zstd.Joined.Stored.Compact.Volume

/-- An integer maximum, with a one-unit gap to the preceding grid point. -/
theorem envelope {q t : Nat} (budget : t+45*q ≤ 1966096) :
    t * (q+2) ≤ 21477152137 := by
  by_cases early : q < 21845
  · let d := 21845-q
    have a : t ≤ 983071+45*d := by unfold d;omega
    have b : 45*(q+2) ≤ 983071 := by omega
    have c := Nat.mul_le_mul_left d b
    rw [Nat.mul_left_comm,← Nat.mul_assoc,Nat.mul_comm d 983071] at c
    have h := Nat.mul_le_mul_right (q+2) a
    rw [Nat.add_mul] at h
    unfold d at *
    omega
  · let d := q-21845
    have a : t + 45*d ≤ 983071 := by unfold d;omega
    have b : t ≤ 45*21847 := by omega
    have c := Nat.mul_le_mul_right d b
    rw [Nat.mul_comm 45 21847,Nat.mul_assoc] at c
    rw [show q+2 = 21847+d by unfold d;omega,Nat.mul_add,Nat.mul_comm t 21847]
    omega

theorem bound (u : Bool) {i n : Nat} (fits : i+n ≤ 131072) :
    countKeys u i n ≤ 87991892305289 := by
  have lit : ((litKind u).classes i).length ≤ 4097 := by
    have := Kind.sizes i
    cases u
    · change (Kind.raw.classes i).length ≤ _;omega
    · change (Kind.constant.classes i).length ≤ _;split at this <;> omega
  have seq : (Kind.sequences.classes (i/3)).length ≤ i/3+2 := by
    rw [(Kind.sizes _).2.2]
    split <;> omega
  rw [← computed,size,Nat.mul_left_comm]
  have top := envelope (q := i/3) (t := 15*(n+1)+1) (by omega)
  apply Nat.le_trans (Nat.mul_le_mul lit (Nat.mul_le_mul_left _ seq))
  exact Nat.le_trans (Nat.mul_le_mul_left _ top) (Nat.le_refl _)

theorem attained (u : Bool) : countKeys u 65535 65537 = 87991892305289 := by
  cases u <;> decide

theorem width : 2^46 < 87991892305289 ∧ 87991892305289 ≤ 2^47 := by decide

end RCompress.Zstd.Joined.Stored.Compact.Volume
