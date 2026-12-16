import RCompress.Formats.Deflate.Learned.LearnedRunBudget
import RCompress.Formats.Deflate.Learned.LearnedRoundedLoss
import RCompress.Formats.Deflate.Learned.DistanceVectors

namespace RCompress.Deflate.Learned.Run
open LZ Wave Wave.Joint

def preset (f : Bool) : Option Bytes := if f then none else some [0]

theorem spell (f : Bool) {w k : Nat} (wide : 0 < w) (le : k ≤ 7) :
    let ts := place f w k
    let bytes := (book f).raw ts
    Spelling (book f) (history f) (zeros (size f)) bytes ts (232-k) ∧ bytes.length = 29 := by
  have real := (attain wide f le).1
  have limit := real.size.2
  exact ⟨real,by omega⟩

theorem zlib (f : Bool) {w k : Nat} (wide : 0 < w) (le : k ≤ 7) (level : Nat) :
    let out := zeros (size f)
    let wire := (book f).zlib (preset f) level (place f w k) out
    Zlib.decode (preset f) out.length wire = some out ∧ wire.length = if f then 35 else 39 := by
  have ⟨spelling,sz⟩ := spell f wide le
  have ⟨src,ready⟩ := spelling.legal
  have hist : history f = (preset f).getD [] := by cases f <;> rfl
  rw [hist] at src
  refine ⟨Model.zlib_ok ready src _ (Nat.le_refl _),?_⟩
  cases f <;> simp [Model.zlib,Zlib.wrap,preset,Zlib.dictID,Zlib.Header.bytes] <;> omega

theorem gzip {w k : Nat} (wide : 0 < w) (le : k ≤ 7)
    {head : Gzip.Header} (valid : head.Valid) :
    let out := zeros 71
    let wire := (book true).gzip head (place true w k) out
    Gzip.decode out.length wire = some out ∧ wire.length = head.bytes.length+37 := by
  have ⟨spelling,sz⟩ := spell true wide le
  have ⟨src,ready⟩ := spelling.legal
  refine ⟨Model.gzip_ok ready src valid (Nat.le_refl _),?_⟩
  rw [((book true).sizes head (place true w k) (zeros 71) none 0).1,sz]

end RCompress.Deflate.Learned.Run
