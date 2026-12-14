import RCompress.Algorithms.FlagTail

namespace RCompress.Deflate.Splice.Patch
open Wire Align

/-- Emit source range [0,slot), one replacement byte, source
    range [slot+1,stop), and the appended bytes. The suffix of
    the original source beyond stop is discarded. -/
structure Edit where
  slot : Nat
  byte : UInt8
  stop : Nat
  tail : Bytes
  deriving Repr, BEq

def Edit.apply (e : Edit) (src : Bytes) :=
  src.take e.slot ++ (e.byte :: (src.drop (e.slot+1)).take (e.stop-(e.slot+1))) ++ e.tail

def mark (a : Array UInt8) (i stop : Nat) (tail : Bytes) : Edit :=
  ⟨i/8,Wire.clear (i%8) (a[i/8]?.getD 0),stop,tail⟩

def combine (a : Array UInt8) (i p : Nat) (b extra : Bits) : Edit :=
  let h := b.drop (p%8)
  if extra.take h.length = h then
    mark a i a.size (pack (extra.drop h.length))
  else mark a i (p/8) (pack (b.take (p%8) ++ extra))

def compile (a : Array UInt8) (i p : Nat) (extra : Bits) : Edit :=
  combine a i p (view a p) extra

def render (bs : Array UInt8) (xs ps : List Piece) :=
  let p := position xs
  compile bs (flag 0 xs) p (before p ps)

variable {orig : Bytes} {xs ps : List Piece} {h : Bits} {i j : Nat}

theorem marked (early : i/8 < j) (le : j ≤ orig.length) (tail : Bytes) :
    (mark orig.toArray i j tail).apply orig =
      (Wire.reset orig i).take j ++ tail := by
  have idx : i/8 < orig.length := by omega
  rw [Edit.apply,mark,Wire.reset,List.modify_eq_take_cons_drop idx,List.take_append]
  simp only [List.getElem?_toArray,List.getElem?_eq_getElem idx,Option.getD_some,
    List.length_take,Nat.min_eq_left (Nat.le_of_lt idx)]
  have keep : (orig.take (i/8)).length ≤ j := by rw [List.length_take];omega
  rw [List.take_of_length_le keep,show j-i/8 = j-(i/8+1)+1 by omega,List.take_succ_cons]

theorem rewrite (loc : Located orig xs h) :
    (render orig.toArray xs ps).apply orig = commit (xs++ps) := by
  let p := endAt 0 xs
  have len : (before 0 xs).length = p := by simp [byteCount,p,endAt]
  have joined : commit (xs++ps) = pack (before 0 xs ++ before p ps) := by
    rw [committed,Pad.beforeParts]
  have old : flag 0 xs/8 < p/8 := loc.earlier
  have cap : p/8 ≤ orig.length := by have := loc.size;unfold p;omega
  rw [render,position,end_eq,compile,combine]
  simp only [← show p = endAt 0 xs from rfl,show (view orig.toArray p).drop (p%8) = h from (parts loc).2,
    show (view orig.toArray p).take (p%8) = (before 0 xs).drop (8*(p/8)) from (parts loc).1,
    List.size_toArray]
  split
  next fits =>
    rw [marked (Nat.lt_of_lt_of_le old cap) (Nat.le_refl _),List.take_of_length_le
        (by rw [resetLength];exact Nat.le_refl _),← pack_append,loc.opened,joined,List.append_assoc]
    have eq := List.take_append_drop h.length (before p ps)
    rw [fits] at eq
    rw [eq]
  next differs =>
    rw [marked old cap,← pack_append,unpackTake,loc.opened,joined,
      List.take_append_of_le_length (by omega),← List.append_assoc,
      List.take_append_drop]

end RCompress.Deflate.Splice.Patch
