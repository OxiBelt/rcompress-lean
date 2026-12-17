import RCompress.Formats.Brotli.Segmentation.OrderedFragments

namespace RCompress.Brotli.Segment

namespace Lane

namespace Pieces

def read (rows : Array Bytes) (bits : Array Bool) (i : Nat) : Option UInt8 := do
  let j := anchor bits i
  let p ← rows[j]?
  p[i-j]?

def shuffled (op : Rewrite) (every : Bool) (xs : Bytes) :=
  let marks := prefixFlags op 0 xs
  let rows := (stage op every true xs marks).toArray
  let bits := marks.toArray
  List.ofFn fun i : Fin xs.length => (read rows bits i.val).getD 0

theorem exactRead (op : Rewrite) (every : Bool) {xs : Bytes} {i : Nat}
    (live : i < xs.length) :
    read (columns op every true xs).toArray (flags op 0 xs).toArray i =
      (applyUnits op every xs)[i]? := by
  obtain ⟨a,p,r,_,_,owner,_,_⟩ := describes op every true xs i live
  have good : a.length < xs.length := Nat.lt_of_le_of_lt owner.before live
  rw [← gather op every live]
  simp only [read,List.getElem?_toArray,anchor_eq,nearest owner,slot op every true xs _ good,
    Option.bind_eq_bind,Option.bind_some,atByte,localCell,cell,owner.begins,↓reduceIte,Bool.true_and]

theorem same : Correct shuffled := by
  intro op every xs
  rw [shuffled,maskEq op xs (widthPos op)]
  apply List.ext_getElem
  · simp [units_length]
  · intro i hi bound
    have good : i < xs.length := by simpa using hi
    rw [List.getElem_ofFn]
    change (read (columns op every true xs).toArray (flags op 0 xs).toArray i).getD 0 = _
    rw [exactRead op every good,List.getElem?_eq_getElem bound];rfl

theorem validRead (op : Rewrite) (every : Bool) {xs : Bytes} {i : Nat}
    (live : i < xs.length) :
    (read (columns op every true xs).toArray (flags op 0 xs).toArray i).isSome := by
  rw [exactRead op every live,List.getElem?_eq_getElem (by rw [units_length];exact live)]
  rfl

end Pieces

end Lane

end RCompress.Brotli.Segment
