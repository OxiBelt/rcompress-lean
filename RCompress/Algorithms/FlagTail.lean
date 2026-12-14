import RCompress.Cost.FlagLower

namespace RCompress.Deflate.Splice.Patch
open Wire Align

/-- Empty for an aligned source, otherwise the single octet
    containing both live and ignored bits. -/
def view (a : Array UInt8) (p : Nat) : Bits :=
  if p%8 = 0 then [] else octet (a[p/8]?.getD 0)

def hint (a : Array UInt8) (p : Nat) := (view a p).drop (p%8)
def live (a : Array UInt8) (p : Nat) := (view a p).take (p%8)

variable {orig : Bytes} {xs : List Piece} {h : Bits} {p i : Nat}

theorem wholeByte (bs : Bytes) (p : Nat) (n : 8*bs.length = p+padding p) :
    view bs.toArray p = (unpack bs).drop (8*(p/8)) := by
  rw [view,← unpackDrop]
  unfold padding at n
  split
  next zero =>
    rw [List.drop_eq_nil_of_le (by omega)];rfl
  next no =>
    have last : p/8 < bs.length := by omega
    rw [List.getElem?_toArray,List.getElem?_eq_getElem last,Option.getD_some,
      List.drop_eq_getElem_cons last,List.drop_eq_nil_of_le (by omega)]
    simp [unpack_cons]

theorem suffix (i n : Nat) (old : i/8 < n) (bs : Bytes) :
    (Wire.reset bs i).drop n = bs.drop n := by
  apply List.ext_getElem?
  intro j
  rw [List.getElem?_drop,List.getElem?_drop,resetSame (by omega)]

theorem splitTail (loc : Located orig xs h) :
    view orig.toArray (endAt 0 xs) =
      (before 0 xs).drop (8*(endAt 0 xs/8)) ++ h := by
  have s := loc.size
  rw [loc.padding] at s
  have le : 8*(endAt 0 xs/8) ≤ (before 0 xs).length := by rw [byteCount,endAt];omega
  rw [wholeByte orig _ s,← unpackDrop,← suffix (flag 0 xs) _ loc.earlier,
    unpackDrop,loc.opened,List.drop_append,Nat.sub_eq_zero_of_le le,List.drop_zero]

theorem parts (loc : Located orig xs h) :
    live orig.toArray (endAt 0 xs) = (before 0 xs).drop (8*(endAt 0 xs/8)) ∧
    hint orig.toArray (endAt 0 xs) = h := by
  have e : ((before 0 xs).drop (8*(endAt 0 xs/8))).length = endAt 0 xs%8 := by
    rw [List.length_drop,byteCount,endAt];omega
  rw [live,hint,splitTail loc]
  exact ⟨by rw [← e,List.take_left],by rw [← e,List.drop_left]⟩

end RCompress.Deflate.Splice.Patch
