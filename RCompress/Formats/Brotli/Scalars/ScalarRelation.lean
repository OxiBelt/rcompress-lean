import RCompress.Formats.Brotli.Scalars.PayloadRebuild

namespace RCompress.Brotli.Scalars

/-- Independent byte relation for one candidate group, including
    unmatched or incomplete groups which transmit unchanged. -/
def Changes (n : Nat) (before after : Bytes) :=
  (image after).shape = (image before).shape ∧
  (image after).value = ((image before).value+n)%modulus before

def move (n : Nat) (xs : Bytes) : Bytes :=
  assemble (image xs).shape ((image xs).value+n)

theorem moved (n : Nat) (xs : Bytes) :
    image (move n xs) =
      ⟨(image xs).shape,((image xs).value+n)%modulus xs⟩ :=
  fields (legal xs) _

theorem exact (n : Nat) (xs ys : Bytes) : move n xs = ys ↔ Changes n xs ys := by
  rw [← faithful,moved]
  generalize h : image ys = v
  obtain ⟨a,b⟩ := v
  simp only [Changes,h,Image.mk.injEq]
  exact and_congr eq_comm eq_comm

theorem trivialMove (xs : Bytes) : move 0 xs = xs := by
  rw [← faithful,moved,Nat.add_zero,Nat.mod_eq_of_lt (digitRange xs)]

theorem fixed (n : Nat) (xs : Bytes) : modulus (move n xs) = modulus xs := by
  rw [modulus,moved];rfl

theorem add (a b : Nat) (xs : Bytes) : move b (move a xs) = move (a+b) xs := by
  rw [← faithful,moved,fixed,moved,moved]
  simp only [Nat.mod_add_mod,Nat.add_assoc]

theorem positive (xs : Bytes) : 0 < modulus xs :=
  Nat.lt_of_le_of_lt (Nat.zero_le _) (digitRange xs)

theorem reduce (n : Nat) (xs : Bytes) : move (n%modulus xs) xs = move n xs := by
  rw [← faithful,moved,moved,Nat.add_mod_mod]

end RCompress.Brotli.Scalars
