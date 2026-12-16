import RCompress.Formats.Deflate.Coupled.HeightBands
import RCompress.Formats.Deflate.Coupled.MarkedZone
import RCompress.Formats.Deflate.Coupled.UniformSupport
import RCompress.Formats.Deflate.Coupled.TinyWitness

namespace RCompress.Deflate.Coupled.Band
open RCompress.Deflate.Dynamic RCompress.Deflate.Dynamic.Floor Wire PrefixCode

open RCompress.Deflate.Learned

theorem necessary {b : Books} {bits : Bits} {x : UInt8}
    (valid : HeaderSpec .complete b bits)
    (lit : 0 < width b.literals x.toNat)
    (small : 3+bits.length+(width b.literals x.toNat+width b.literals 256) ≤ 96) :
    Region x.toNat ∧ Floor.support b.literals ≤ 16 := by
  cases valid with
  | @trees m head code desc l d path legal =>
    obtain ⟨v,rfl⟩ := meta_encoding.mp desc
    unfold Metadata.valid at v
    have len : 257 ≤ b.literals.length := by omega
    have tail : 1 ≤ b.distances.length := by omega
    rw [List.length_append,meta_size] at small
    obtain ⟨h,t,payment⟩ := levels path legal len tail (by omega) lit (by omega)
    obtain ⟨low,dd⟩ := supports path legal lit h t
    have short : code.length < 50 := by unfold Levels at payment;omega
    obtain ⟨s,j,bill,tiles,charged⟩ := detail path
    have after := trailing bill len tail legal.1 short
    have active := bill.active
    have plus : Floor.support (b.literals++b.distances) =
        Floor.support b.literals+Floor.support b.distances := List.countP_append
    have entry := bill.entry rfl (by have := sizePos lit;omega)
    have long : 2 ≤ s.longs := by
      have cap := bill.capacity
      rw [List.length_append] at cap
      omega
    have both : 2^heightKey m = 2 ∨ 2*2^heightKey m ≤ s.direct+6*s.repeats ∨
        0 < s.zeros ∨ 3 ≤ s.longs := by omega
    have bound := sizes (capacity m) bill.live charged entry long tiles.count.1
      (by omega) both payment
    by_cases many : 2 ≤ s.direct
    · have keep := reserve tiles many bound (by omega) after len tail legal.1
      refine ⟨zone tiles bound keep x.toNat_lt lit legal.1,?_⟩
      have q := bound.2.2 many
      have two := bound.1
      unfold quota at q
      omega
    · have cap := bound.2.1
      unfold quota at cap
      have result := solid tiles (by omega) lit legal.1 b.left legal.2.1 (by omega)
      exact ⟨.inr (.inr result.1), result.2⟩

theorem excludes {b : Model} {x : UInt8} {raw : Bytes} {cost : Nat}
    (wire : Single x b raw cost) (out : ¬ Region x.toNat) :
    97 ≤ cost ∧ 13 ≤ raw.length := by
  obtain ⟨on,rfl,n⟩ := unique wire
  have neg : ¬ b.bitCount [.lit x] ≤ 96 := by
    rw [charged]
    exact fun small => out (necessary b.valid on small).1
  omega

end RCompress.Deflate.Coupled.Band
