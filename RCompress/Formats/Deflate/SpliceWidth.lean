import RCompress.Algorithms.DeflateBands
import RCompress.Formats.Deflate.Dynamic

namespace RCompress.Deflate.Splice
open Wire LZ

/-- Extra representation for measuring bits without reconstructing words. -/
structure Prices (ll dd : Alphabet) where
  cost : Item → Nat
  correct : ∀ i, permitted ll dd i → cost i = (emit ll dd i).length

def widths (l d : Nat → Nat) : Item → Nat
  | none => l 256
  | some (.lit b) => l b.toNat
  | some (.copy dist len) =>
    let x := Arithmetic.length len
    let y := Arithmetic.distance dist
    l (257+x.symbol)+x.width+d y.symbol+y.width

def layout (ll dd : Alphabet) (l d : Nat → Nat)
    (left : ∀ s, l s = (ll.word s).length)
    (right : ∀ s, d s = (dd.word s).length) : Prices ll dd where
  cost := widths l d
  correct i h := by
    match i with
    | none => exact left _
    | some (.lit t) => exact left _
    | some (.copy dist len) =>
      obtain ⟨lo,hi,small,big,_⟩ := h
      simp only [widths,Arithmetic.distance_eq small big,Arithmetic.length_eq lo hi,
        Arithmetic.Cell,emit,List.length_append,left,right,lengthSymbol,Band.tailBits,low_length]

def standard : Prices fixedLL fixedD :=
  layout _ _ symbolWidth (fun _ => 5)
    (by intro s;exact (high_length ..).symm) (by intro s;exact (high_length ..).symm)

def table (xs : List Nat) : Nat → Nat :=
  let arr := xs.toArray
  fun i => arr[i]?.getD 0

def custom (b : Dynamic.Books) : Prices b.ll b.dd :=
  layout _ _ (table b.literals) (table b.distances)
    (by intro s;simp only [table,List.getElem?_toArray];exact (PrefixCode.book_size ..).symm)
    (by intro s;simp only [table,List.getElem?_toArray];exact (PrefixCode.book_size ..).symm)

end RCompress.Deflate.Splice
