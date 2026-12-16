import RCompress.Formats.Brotli.Scalars.FieldInverse

namespace RCompress.Brotli.Scalars

def Legal : Fixed → Prop
  | .passthrough xs => image xs = ⟨.passthrough xs,0⟩
  | .seven => True
  | .eleven b => b < 4
  | .sixteen b c => b < 4 ∧ c < 4
  | .twentyOne b c d => b < 4 ∧ c < 4 ∧ d < 4

theorem byteTag (x : UInt8) : x.toNat/64 < 4 := by have := x.toNat_lt;omega

theorem legal (xs : Bytes) : Legal (image xs).shape := by
  generalize eq : image xs = v
  have h := eq
  unfold image at eq
  split at eq
  all_goals try split at eq
  all_goals cases eq
  all_goals first | trivial | exact byteTag _ | exact ⟨byteTag _,byteTag _⟩ |
    exact ⟨byteTag _,byteTag _,byteTag _⟩ |
    exact h

theorem fields {s : Fixed} (ok : Legal s) (n : Nat) :
    image (assemble s n) = ⟨s,n%s.modulus⟩ := by
  cases s with
  | passthrough raw =>
    simp only [assemble,Fixed.modulus,Nat.mod_one]
    exact ok
  | seven =>
    have first : lead (UInt8.ofNat (n%128)) = .one :=
      (classifies _).1.mpr (by rw [UInt8.toNat_ofNat'];omega)
    simp only [assemble,image,first,↓reduceIte,Image.mk.injEq,UInt8.toNat_ofNat',Fixed.modulus]
    exact ⟨trivial,by omega⟩
  | eleven b =>
    have first : lead (UInt8.ofNat (192+(n/64)%32)) = .two :=
      (classifies _).2.1.mpr (by rw [UInt8.toNat_ofNat'];omega)
    change b < 4 at ok
    simp only [assemble,image,first,↓reduceIte,Image.mk.injEq,tailByte,UInt8.toNat_ofNat',
      Fixed.modulus,Fixed.eleven.injEq]
    omega
  | sixteen b c =>
    have first : lead (UInt8.ofNat (224+(n/4096)%16)) = .three :=
      (classifies _).2.2.1.mpr (by rw [UInt8.toNat_ofNat'];omega)
    change b < 4 ∧ c < 4 at ok
    simp only [assemble,image,first,↓reduceIte,Image.mk.injEq,tailByte,UInt8.toNat_ofNat',
      Fixed.modulus,Fixed.sixteen.injEq]
    omega
  | twentyOne b c d =>
    have first : lead (UInt8.ofNat (240+(n/262144)%8)) = .four :=
      (classifies _).2.2.2.1.mpr (by rw [UInt8.toNat_ofNat'];omega)
    change b < 4 ∧ c < 4 ∧ d < 4 at ok
    simp only [assemble,image,first,↓reduceIte,Image.mk.injEq,tailByte,UInt8.toNat_ofNat',
      Fixed.modulus,Fixed.twentyOne.injEq]
    omega

end RCompress.Brotli.Scalars
