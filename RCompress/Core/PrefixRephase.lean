import RCompress.Core.FirstPad
import RCompress.Spec.LZ

namespace RCompress.Wire.FirstPad

def extent (old n : Nat) := (old+n+7)/8

def split (cut : Option Nat) (bs : Bits) := cut.getD bs.length

/-- The caller knows the old header width and how many uninterpreted
    body bits precede the first required alignment (or the stream end). -/
def patch (xs : Bytes) (old n : Nat) (fresh : Bits) : Bytes :=
  let k := extent old n
  let pre := ((unpack (xs.take k)).drop old).take n
  pack (fresh ++ pre) ++ xs.drop k

theorem size (header pre : Bits) :
    (pack (header++pre)).length = extent header.length pre.length := by
  rw [pack_length,List.length_append];rfl

theorem separated (header pre suffix : Bits) :
    pack (header ++ (pre ++ zeros (header.length+pre.length) ++ suffix)) =
      pack (header++pre) ++ pack suffix := by
  rw [← List.length_append,← pack_append,unpack_pack,align]
  simp only [zeros,List.append_assoc]

theorem patch_prefix (old fresh pre : Bits) (suffix : Bytes) :
    patch (pack (old++pre) ++ suffix) old.length pre.length fresh =
      pack (fresh++pre) ++ suffix := by
  simp only [patch,← size old pre,List.take_left,List.drop_left,unpack_pack,
    align,List.append_assoc,List.drop_left,List.take_left]

variable {old bs : Bits} {cut : Option Nat}

theorem both (ok : Fits old.length bs cut) (fresh : Bits) :
    ∃ pre suffix,
      split cut bs = List.length pre ∧
      pack (old++bs) = pack (old++pre) ++ suffix ∧
      pack (fresh++adjust old.length fresh.length cut bs) = pack (fresh++pre) ++ suffix := by
  cases cut with
  | none => exact ⟨bs,[],rfl,(List.append_nil _).symm,(List.append_nil _).symm⟩
  | some k =>
    obtain ⟨pre,tail,rfl,rfl⟩ := ok
    exact ⟨pre,pack tail,rfl,separated ..,by rw [earlier,separated]⟩

theorem correct (ok : Fits old.length bs cut) (fresh : Bits) :
    patch (pack (old++bs)) old.length (split cut bs) fresh =
      pack (fresh++adjust old.length fresh.length cut bs) := by
  obtain ⟨pre,suffix,n,origin,dest⟩ := both ok fresh
  rw [n,origin,dest,patch_prefix]

theorem price (ok : Fits old.length bs cut) (fresh : Bits) :
    let n := split cut bs
    (pack (fresh++adjust old.length fresh.length cut bs)).length =
      extent fresh.length n + ((pack (old++bs)).length-extent old.length n) := by
  obtain ⟨pre,suffix,n,origin,dest⟩ := both ok fresh
  rw [n,origin,dest]
  simp only [List.length_append,size,Nat.add_sub_cancel_left]

end RCompress.Wire.FirstPad
