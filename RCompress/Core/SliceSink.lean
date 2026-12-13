import RCompress.Core.Descending

namespace RCompress.Wire.Descending

def lowerWidth (s : Descending) (r : Reservoir) := r.size + s.rest.size - 8

def highByte (s : Descending) (r : Reservoir) :=
  r.data / 2^(s.lowerWidth r) + 2^(8-s.rest.size) * s.rest.data

def bottom (s : Descending) (r : Reservoir) : Reservoir :=
  ⟨r.data % 2^(s.lowerWidth r),s.lowerWidth r⟩

/-- Form the first complete byte before the shift would create a wide word. -/
def sliced (s : Descending) (r : Reservoir) : Descending :=
  if r.size + s.rest.size < 8 then ⟨r.join s.rest,s.output⟩
  else drain ⟨s.bottom r,UInt8.ofNat (s.highByte r) :: s.output⟩

variable {s : Descending} {r : Reservoir}

theorem decompose (room : s.rest.size < 8) (full : 8 ≤ r.size+s.rest.size) :
    (r.join s.rest).data % 2^(s.lowerWidth r) = (s.bottom r).data ∧
    (r.join s.rest).data / 2^(s.lowerWidth r) = s.highByte r := by
  have factor : 2^r.size = 2^(s.lowerWidth r)*2^(8-s.rest.size) := by
    rw [← Nat.pow_add,show s.lowerWidth r+(8-s.rest.size) = r.size by unfold lowerWidth;omega]
  simp only [Reservoir.join,factor,Nat.mul_assoc,bottom,highByte,Nat.add_mul_mod_self_left,
    Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),and_self]

theorem sliced_eq (ready : s.Ready) (r : Reservoir) : s.sliced r = s.prepend r := by
  rw [sliced,prepend]
  conv => rhs;rw [drain]
  split
  next small => split <;> first | rfl | contradiction
  next large =>
    obtain ⟨low,high⟩ := decompose ready.2 (Nat.le_of_not_gt large)
    split
    · contradiction
    congr 1
    have rem := congrArg (fun x => Reservoir.mk x (s.lowerWidth r)) low.symm
    rw [← high,show s.bottom r = _ from rem]
    rfl

theorem clipped (ready : s.Ready) (ok : r.Valid) (cap : r.size ≤ 11)
    (full : 8 ≤ r.size+s.rest.size) :
    s.lowerWidth r ≤ 10 ∧ s.highByte r < 256 ∧
      (s.bottom r).data < 1024 ∧ 2^(8-s.rest.size)*s.rest.data < 256 := by
  have short := ready.2
  have low : s.lowerWidth r ≤ 10 := by unfold lowerWidth;omega
  have bottomLimit := Nat.lt_of_lt_of_le (Nat.mod_lt r.data (Nat.two_pow_pos (s.lowerWidth r)))
    (Nat.pow_le_pow_right (by decide : 0 < 2) low)
  have high := (decompose short full).2
  have bound : s.highByte r < 256 := by
    rw [← high,Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)]
    change (r.join s.rest).data < 2^8*2^(s.lowerWidth r)
    rw [← Nat.pow_add,show 8 + s.lowerWidth r = (r.join s.rest).size by
      unfold lowerWidth Reservoir.join;dsimp only;omega]
    exact Reservoir.join_valid ok ready.1
  exact ⟨low,bound,bottomLimit,Nat.lt_of_le_of_lt (Nat.le_add_left _ _) bound⟩

end RCompress.Wire.Descending
