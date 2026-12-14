import RCompress.Formats.Deflate.FlagCut

namespace RCompress.Deflate.Splice.Patch
open Wire Align

variable {orig : Bytes} {xs ps : List Piece} {h : Bits}

theorem Located.size (loc : Located orig xs h) : 8*orig.length = endAt 0 xs + h.length := by
  have eq := congrArg List.length loc.original
  rw [unpack_length,List.length_append] at eq
  simpa [endAt] using eq

theorem spanHead (aligned : endAt 0 (xs++ps)%8 = 0) :
    unpack (commit (xs++ps)) = before 0 xs ++ before (endAt 0 xs) ps := by
  rw [committed,unpack_pack,align_already,Pad.beforeParts]
  rw [byteCount];simpa [endAt] using aligned

theorem whole (loc : Located orig xs h) (aligned : endAt 0 (xs++ps)%8 = 0) :
    (commit (xs++ps)).take orig.length = Wire.reset orig (flag 0 xs) ↔
      Pad.matchBits h (before (endAt 0 xs) ps) := by
  have eq : (before 0 xs).length = endAt 0 xs := by simp [byteCount,endAt]
  have size := loc.size
  have iff : ∀ a b : Bytes, a = b ↔ unpack a = unpack b :=
    fun _ _ => ⟨congrArg _,unpack_injective⟩
  rw [iff,unpackTake,spanHead aligned,loc.opened,List.take_append,
    List.take_of_length_le (by omega : (before 0 xs).length ≤ 8*orig.length),
    show 8*orig.length-(before 0 xs).length = h.length by omega,
    List.append_cancel_left_eq];rfl

theorem prefixEq (loc : Located orig xs h) (aligned : endAt 0 (xs++ps)%8 = 0) :
    (commit (xs++ps)).take (endAt 0 xs/8) =
      (Wire.reset orig (flag 0 xs)).take (endAt 0 xs/8) := by
  have eq : 8*(endAt 0 xs/8) ≤ (before 0 xs).length := by rw [byteCount,endAt];omega
  apply unpack_injective
  rw [unpackTake,unpackTake,spanHead aligned,loc.opened,
    List.take_append_of_le_length eq,List.take_append_of_le_length eq]

theorem prior (loc : Located orig xs h) (aligned : endAt 0 (xs++ps)%8 = 0)
    {j : Nat} (early : j < endAt 0 xs/8) :
    (commit (xs++ps))[j]? = (Wire.reset orig (flag 0 xs))[j]? := by
  have eq := congrArg (fun (l : Bytes) => l[j]?) (prefixEq loc aligned)
  simpa [List.getElem?_take,early] using eq

theorem room (loc : Located orig xs h) (aligned : endAt 0 (xs++ps)%8 = 0) :
    orig.length ≤ (commit (xs++ps)).length := by
  have size := loc.size
  have bits := loc.padding
  have le := congrArg List.length (spanHead aligned)
  rw [unpack_length,List.length_append,byteCount] at le
  simp only [endAt,padding] at size bits;omega

end RCompress.Deflate.Splice.Patch
