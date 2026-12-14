import RCompress.Formats.Zstd.LeastLiterals

namespace RCompress.Zstd.Literals.Short
open Wire

theorem interval {h : Header} {bs : Bits} (ok : BitsSpec h bs) :
    8*width h ≤ bs.length ∧ bs.length ≤ 8*(width h+2) := by
  cases ok with
  | @coded k n m f lo hi range a b extra =>
    have forms : f = 0 ∨ f = 1 ∨ f = 2 ∨ f = 3 := by omega
    rcases forms with rfl|rfl|rfl|rfl <;>
      simp [extent,width,Nat.not_lt.mpr lo] at a b ⊢ <;>
      repeat' first | omega | split
  | small kind bound | medium kind bound | large kind bound =>
    simp [width,raw,kind] <;> grind

theorem least {h : Header} {wire : Bytes} (ok : HeaderSpec h wire) :
    HeaderSpec h (choose h) ∧ (choose h).length ≤ wire.length ∧
    wire.length ≤ (choose h).length+2 := by
  have len := interval ok
  rw [unpack_length] at len
  rw [size]
  exact ⟨representable ok,by omega,by omega⟩

theorem unchanged {h : Header} {wire : Bytes} (ok : HeaderSpec h wire)
    (tail : Bytes) : readHeader (choose h++tail) = readHeader (wire++tail) := by
  rw [header_iff.mpr ⟨wire,ok,rfl⟩,header_iff.mpr ⟨_,(least ok).1,rfl⟩]

end RCompress.Zstd.Literals.Short
