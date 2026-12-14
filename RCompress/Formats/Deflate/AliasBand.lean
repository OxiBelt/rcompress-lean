import RCompress.Formats.Deflate.Item

namespace RCompress.Deflate.Variant
open Wire

/-- Supplement only the last unused offset of index 27 (symbol 284).
    The default grammar and all other indices are unchanged. -/
def Length (i n : Nat) (bs : Bits) :=
  Band.Extra lengths i n bs ∨ (i = 27 ∧ n = 258 ∧ Field 5 31 bs)

def readLength (i : Nat) (bs : Bits) : Option (Nat × Bits) :=
  if i = 27 then (readLow 5 bs).map fun (off,r) => (227+off,r)
  else Band.parse lengths i bs

variable {i n : Nat} {bs rest : Bits}

theorem full : Length 27 n bs ↔ 227 ≤ n ∧ n ≤ 258 ∧ bs = low 5 (n-227) := by
  have index : lengths[27]? = some ⟨227,257,5⟩ := by decide +kernel
  constructor
  · rintro (⟨b,atIndex,lower,upper,tail⟩|⟨_,rfl,tail⟩)
    · rw [index,Option.some.injEq] at atIndex
      subst b
      exact ⟨lower,Nat.le_trans upper (by decide),(field_iff.mp tail).2⟩
    · exact ⟨by decide,by decide,(field_iff.mp tail).2⟩
  · rintro ⟨lower,upper,rfl⟩
    by_cases last : n = 258
    · subst n;exact Or.inr ⟨rfl,rfl,field_iff.mpr ⟨by decide,rfl⟩⟩
    · exact Or.inl ⟨_,index,lower,by change n ≤ 257;omega,
        field_iff.mpr ⟨by change n-227 < 2^5;omega,rfl⟩⟩

theorem read_iff :
    readLength i bs = some (n,rest) ↔ ∃ a, Length i n a ∧ bs = a++rest := by
  by_cases equal : i = 27
  · subst i
    simp only [readLength,↓reduceIte,Option.map_eq_some_iff,Prod.exists,readLow_iff,
      Prod.mk.injEq,full]
    constructor
    · rintro ⟨x,_,⟨fit,rfl⟩,rfl,rfl⟩
      exact ⟨_,⟨by omega,by omega,rfl⟩,by rw [Nat.add_sub_cancel_left]⟩
    · rintro ⟨_,⟨low,high,rfl⟩,rfl⟩
      exact ⟨n-227,rest,⟨by omega,rfl⟩,by omega,rfl⟩
  · simp [readLength,equal,Band.parse_iff lengths_valid,Length,Band.extra_iff lengths_valid]
    grind

theorem terminal (tail : Bits) :
    Band.parse lengths 27 (low 5 31++tail) = none ∧
    readLength 27 (low 5 31++tail) = some (258,tail) := by
  have index : lengths[27]? = some ⟨227,257,5⟩ := by decide +kernel
  simp [readLength,Band.parse,index,readLow_emit (by decide : 31 < 2^5)]

end RCompress.Deflate.Variant
