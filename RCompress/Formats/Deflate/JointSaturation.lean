import RCompress.Formats.Deflate.JointLengths

namespace RCompress.LZ.Wave.Direct

variable {w d e cap n : Nat}

theorem steady_eq (pos : 0 < d) (full : 2*w-2 ≤ cap) :
    Period.steady w cap d = w := by
  have room := Nat.le_trans (Shortcut.sufficient w w d) full
  rw [Shortcut.need,Nat.min_self,← Shortcut.fit pos] at room
  exact Nat.min_eq_left room

theorem notEarlier (a : Carry) (k : Nat) : ¬ Better (offer a k) a := by
  simp only [Better,offer];split <;> dsimp only <;> omega

theorem necessary (wide : 0 < w) (live : 0 < n) (one : 0 < d) (two : 0 < e)
    (full : 2*w-2 ≤ cap) (ok : Shape.Dominates w cap n d e) :
    min w e ≤ min w d := by
  apply Nat.le_of_not_gt
  intro smaller
  let i := min w e-1
  have pos : 0 < i := by omega
  have fit : i ≤ w := by omega
  have right : min w e-i = 1 := by omega
  have left : min w d-i = 0 := by omega
  have agree := ok i pos fit
  simp only [Shape.act,Period.transfer,Period.free,steady_eq one full,steady_eq two full,left,right,
    Nat.sub_zero,ite_eq_right (Nat.not_le_of_gt live)] at agree
  cases n with
  | zero => contradiction
  | succ n =>
    cases n with
    | zero =>
      rw [ite_eq_left (Nat.le_refl _)] at agree
      simp [charge,Better] at agree
    | succ n =>
      rw [ite_eq_right (by omega : ¬n+1+1 ≤ 1),Nat.add_sub_cancel,Nat.add_sub_cancel,
        successor _ wide] at agree
      exact notEarlier _ _ agree

theorem saturation (wide : 0 < w) (live : 0 < n) (one : 0 < d) (two : 0 < e)
    (full : 2*w-2 ≤ cap) :
    Shape.check w cap n d e ↔ min w e ≤ min w d := by
  rw [Shape.exact wide live one two]
  refine ⟨necessary wide live one two full,fun le => Shape.enough wide two ⟨le,?_⟩⟩
  rw [steady_eq one full,steady_eq two full]
  exact Nat.le_refl _

end RCompress.LZ.Wave.Direct

namespace RCompress.Deflate.JointFixed
open LZ LZ.Wave Joint

variable {w cap n d e : Nat}

theorem mono (one : 0 < d) (le : d ≤ e) (high : e ≤ 32768) :
    distance d ≤ distance e :=
  Wire.Band.selected_mono offsets_ordered distances_valid one le (by omega)

theorem order (wide : 0 < w) (live : 0 < n) (one : 0 < d) (two : 0 < e)
    (full : 2*w-2 ≤ cap) :
    (Test.flat fixedPrice 10).usable w cap (.copy d n) (.copy e n) ↔
      distance d ≤ distance e ∧ min w e ≤ min w d := by
  rw [Test.usable_iff]
  constructor
  · intro yes
    have ⟨code,compare⟩ := (match_iff wide live one two).mp yes.replaces
    have pair := (Joint.additive ..).mp code
    simp only [fixedPrice,Nat.add_le_add_iff_left] at pair
    exact ⟨pair,(Direct.saturation wide live one two full).mp compare⟩
  · rintro ⟨code,compare⟩
    exact .inr ⟨wide,⟨one,live⟩,⟨two,live⟩,(match_iff wide live one two).mpr
      ⟨(Joint.additive ..).mpr (consistent _ _ _ code),
       (Direct.saturation wide live one two full).mpr compare⟩⟩

end RCompress.Deflate.JointFixed

namespace RCompress.LZ.Wave.Direct

def UniformOrder (w cap : Nat) :=
  ∀ d e n, 0 < d → d ≤ cap → 0 < e → e ≤ cap → 0 < n →
    (Shape.check w cap n d e ↔ min w e ≤ min w d)

theorem sharp {w cap : Nat} (wide : 0 < w) (admitted : w ≤ cap) :
    UniformOrder w cap ↔ 2*w-2 ≤ cap := by
  constructor
  · intro all
    apply Nat.le_of_not_gt
    intro low
    have pos : 0 < w-1 := by omega
    have lose := (all (w-1) 1 w pos (by omega) Nat.zero_lt_one (by omega) wide).mpr (by omega)
    have bad := ((Shape.exact wide wide pos Nat.zero_lt_one).mp lose w wide (Nat.le_refl _)).cost
    have div : cap/(w-1) = 1 :=
      Nat.div_eq_of_lt_le (by omega) (by rw [show 1+1 = 2 by rfl];omega)
    have first : Period.steady w cap (w-1) = w-1 := by
      rw [Period.steady,Shortcut.ceiling,div,Nat.one_mul,Nat.max_self,Nat.min_eq_right (by omega)]
    have other : Period.steady w cap 1 = w := by
      rw [Period.steady,Shortcut.ceiling,Nat.div_one,Nat.mul_one];omega
    have drop (d : Nat) : Period.free w d ⟨0,w⟩ = 0 := Nat.sub_eq_zero_of_le (Nat.min_le_left ..)
    simp only [Shape.act,Period.transfer,drop,ite_eq_right (Nat.not_le_of_gt wide),
      Nat.sub_zero,charge,Nat.zero_add,first,other,Nat.div_self pos,Nat.div_eq_of_lt
        (by omega : w-1 < w)] at bad
    omega
  · intro enough d e n one _ two _ live
    exact saturation wide live one two enough

end RCompress.LZ.Wave.Direct
