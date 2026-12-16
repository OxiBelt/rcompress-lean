import RCompress.Formats.Deflate.Coupled.ByteOptimum
import RCompress.Formats.Deflate.Coupled.ShortDecode

namespace RCompress.Deflate.Coupled.Band
open RCompress.Deflate.Dynamic RCompress.Deflate.Dynamic.Floor Wire PrefixCode

open LZ RCompress.Deflate.Learned

theorem replay (x : UInt8) (rest : Bytes)
    {h : Gzip.Header} (valid : h.Valid) (level : Nat) :
    let gz := Gzip.wrap h [x] (encode x)
    let zz := Zlib.wrap none level [x] (encode x)
    readStream .complete 32768 [] 1 (encode x++rest) = some ([x],rest) ∧
    inflate 1 (encode x) = some [x] ∧
    Gzip.decode 1 gz = some [x] ∧ Zlib.decode none 1 zz = some [x] ∧
    gz.length = h.bytes.length+optimum x+8 ∧ zz.length = optimum x+6 := by
  have ok := (output x).1
  obtain ⟨gz,zz,g,z⟩ := wrappers ok valid level
  rw [size] at g z
  obtain ⟨ts,spell⟩ := (output x).1
  exact ⟨follow ok rest,inflate_iff.mpr ⟨Nat.le_refl _,spell.stream⟩,gz,zz,g,z⟩

theorem wrappedOptimal {x : UInt8} {b : Model} {v : Bytes} {m : Nat}
    (ok : Single x b v m) {h : Gzip.Header} (valid : h.Valid) (level : Nat) :
    (Gzip.wrap h [x] (encode x)).length ≤ (Gzip.wrap h [x] v).length ∧
    (Zlib.wrap none level [x] (encode x)).length ≤ (Zlib.wrap none level [x] v).length := by
  have chosen := (output x).1
  obtain ⟨_,_,g,z⟩ := wrappers chosen valid level
  obtain ⟨_,_,g',z'⟩ := wrappers ok valid level
  have := (optimal ok).1
  omega

end RCompress.Deflate.Coupled.Band
