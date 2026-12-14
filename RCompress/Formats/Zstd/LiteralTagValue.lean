import RCompress.Formats.Zstd.LiteralHeader
import RCompress.Core.Reservoir

namespace RCompress.Zstd.Literals.Short
open Wire

/-- The first nibble identifies exactly the five-byte case.
    In this case bytes two through four suffice for the packed
    length and the upper four regenerated-size bits. -/
def Wide (h : Header) (xs : Bits) :=
  (14 ≤ value xs % 16 ↔ xs.length = 40) ∧
    (xs.length = 40 → h.four = true ∧ 2 ≤ h.kind ∧
      value xs / 65536 = h.size/4096 + 64*h.packed ∧ h.size < 262144)

theorem tag {h : Header} {xs : Bits} (ok : BitsSpec h xs) : Wide h xs := by
  unfold Wide
  cases ok with
  | @small k n kind size =>
    have f : k < 2^2 := by omega
    have g : n < 2^5 := size
    simp only [value_append,low_length,value_low f,value_low g,List.length_append,
      List.length_cons,List.length_nil,show value [false] = 0 by rfl]
    omega
  | @medium k n kind size =>
    have f : k < 2^2 := by omega
    have g : n < 2^12 := size
    simp only [value_append,low_length,value_low f,value_low g,List.length_append,
      List.length_cons,List.length_nil,show value [true,false] = 1 by rfl]
    omega
  | @large k n kind size =>
    have f : k < 2^2 := by omega
    have g : n < 2^20 := size
    simp only [value_append,low_length,value_low f,value_low g,List.length_append,
      List.length_cons,List.length_nil,show value [true,true] = 3 by rfl]
    omega
  | @coded k n m f lo hi shape a b bound =>
    have kfit : k < 2^2 := hi
    have ffit : f < 2^2 := shape
    simp only [value_append,low_length,value_low kfit,value_low ffit,value_low a,value_low b,
      List.length_append]
    have cases : f = 0 ∨ f = 1 ∨ f = 2 ∨ f = 3 := by omega
    rcases cases with rfl|rfl|rfl|rfl <;> simp [extent] at a b ⊢ <;> omega

end RCompress.Zstd.Literals.Short
