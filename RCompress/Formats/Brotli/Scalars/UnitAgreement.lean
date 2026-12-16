import RCompress.Formats.Brotli.Scalars.SignedAddend

namespace RCompress.Brotli.Scalars

theorem short (n : Nat) (x : UInt8) (xs : Bytes)
    (few : (x::xs).length < need x) : move n (x::xs) = x::xs := by
  have hi := (range x).2
  have wide := few
  unfold need at wide
  cases xs with
  | nil =>
    have no : lead x ≠ .one := by intro h;rw [h] at wide;contradiction
    simp [move,image,no,assemble]
  | cons y zs =>
    cases zs with
    | nil =>
      have no : lead x ≠ .two := by intro h;rw [h] at wide;contradiction
      simp [move,image,no,assemble]
    | cons z ts =>
      cases ts with
      | nil =>
        have no : lead x ≠ .three := by intro h;rw [h] at wide;contradiction
        simp [move,image,no,assemble]
      | cons => simp only [List.length_cons] at few;omega

theorem full (p : Parameter) (x : UInt8) (xs : Bytes)
    (eq : (x::xs).length = need x) :
    move (displacement p) (x::xs) = shifted p.val (x::xs) := by
  rw [agree]
  unfold need at eq
  cases h : lead x with
  | skip =>
    have no := (classifies x).2.2.2.2.mp h
    have high : ¬x < 128 := by rw [UInt8.lt_iff_toNat_lt,show (128 : UInt8).toNat = 128 by rfl];omega
    simp only [h,Lead.bytes,List.length_cons] at eq
    have nil : xs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst xs
    simp [shifted,high,move,image,h,assemble]
  | one =>
    have lo := (classifies x).1.mp h
    have low : x < 128 := by rw [UInt8.lt_iff_toNat_lt,show (128 : UInt8).toNat = 128 by rfl];omega
    simp only [h,Lead.bytes,List.length_cons] at eq
    have nil : xs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst xs
    simp only [shifted,low,move,image,h,↓reduceIte,assemble,merge]
    rw [Nat.div_eq_of_lt lo]
    simp
  | two =>
    have bound := (classifies x).2.1.mp h
    simp only [h,Lead.bytes,List.length_cons] at eq
    rcases xs with _|⟨y,_|⟨_,_⟩⟩ <;> simp at eq
    simp only [shifted,move,image,h,↓reduceIte,assemble,merge,tailByte]
    rw [show x.toNat / 32 = 6 by omega,Nat.mul_comm 64 (x.toNat%32)]
  | three =>
    have bound := (classifies x).2.2.1.mp h
    simp only [h,Lead.bytes,List.length_cons] at eq
    rcases xs with _|⟨y,_|⟨z,_|⟨_,_⟩⟩⟩ <;> simp at eq
    simp only [shifted,move,image,h,↓reduceIte,assemble,merge,tailByte]
    rw [show x.toNat/16 = 14 by omega,
      show 64*(64*(x.toNat%16)+y.toNat%64)+z.toNat%64 =
        (x.toNat%16)*4096+(y.toNat%64)*64+z.toNat%64 by omega]
  | four =>
    have bound := (classifies x).2.2.2.1.mp h
    simp only [h,Lead.bytes,List.length_cons] at eq
    rcases xs with _|⟨y,_|⟨z,_|⟨w,_|⟨_,_⟩⟩⟩⟩ <;> simp at eq
    simp only [shifted,move,image,h,↓reduceIte,assemble,merge,tailByte]
    rw [show x.toNat/8 = 30 by omega,
      show 64*(64*(64*(x.toNat%8)+y.toNat%64)+z.toNat%64)+w.toNat%64 =
        (x.toNat%8)*262144+(y.toNat%64)*4096+(z.toNat%64)*64+w.toNat%64 by omega]

end RCompress.Brotli.Scalars
