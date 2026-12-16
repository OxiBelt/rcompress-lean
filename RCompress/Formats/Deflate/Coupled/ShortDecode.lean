import RCompress.Formats.Deflate.Coupled.LateLiteral
import RCompress.Formats.Deflate.Learned.DistanceVectors

namespace RCompress.Deflate.Coupled
open LZ Wire RCompress.Deflate.Dynamic RCompress.Deflate.Learned

variable {x : UInt8} {b : Model} {v : Bytes} {k : Nat}

theorem follow (ok : Single x b v k) (more : Bytes) :
    readStream .complete 32768 [] 1 (v++more) = some ([x],more) := by
  obtain ⟨_,spell⟩ := ok
  exact spell.decode (Nat.le_refl _) more

theorem wrappers (ok : Single x b v k)
    {head : Gzip.Header} (valid : head.Valid) (level : Nat) :
    let gz := Gzip.wrap head [x] v
    let zz := Zlib.wrap none level [x] v
    Gzip.decode 1 gz = some [x] ∧ Zlib.decode none 1 zz = some [x] ∧
      gz.length = head.bytes.length+v.length+8 ∧ zz.length = v.length+6 := by
  obtain ⟨_,spell⟩ := ok
  refine ⟨Gzip.decode_iff.mpr ⟨Nat.le_refl _,(Gzip.wrap_spec valid spell.stream).file⟩,
    Zlib.decode_iff.mpr ⟨Nat.le_refl _,Zlib.wrap_valid level spell.stream⟩,?_⟩
  simp [Gzip.wrap,Zlib.wrap,Zlib.dictID,Zlib.Header.bytes,Nat.add_assoc]

theorem wrapped_gap {head : Gzip.Header} (valid : head.Valid) (level : Nat) :
    let big := smaller.raw [.lit 253]
    let small := taller.raw [.lit 253]
    (Gzip.wrap head [253] big).length = (Gzip.wrap head [253] small).length+1 ∧
      (Zlib.wrap none level [253] big).length = (Zlib.wrap none level [253] small).length+1 := by
  obtain ⟨_,_,g1,z1⟩ := wrappers separation.1 valid level
  obtain ⟨_,_,g2,z2⟩ := wrappers separation.2.1 valid level
  have ⟨a,b⟩ := difference
  dsimp only
  omega

end RCompress.Deflate.Coupled
