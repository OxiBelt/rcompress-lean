import RCompress.Formats.Deflate.Learned.SkylineMaximum

namespace RCompress.Deflate.Learned.Skyline.Bank
open RCompress.Deflate.Dynamic

/-- Successful writes can affect only the addressed slot. -/
theorem other (b : Books) (w d : Nat) (q : State) {i : Nat} (ne : key b w d ≠ i) :
    (write b w q d)[i]? = q[i]? := by
  rw [write]
  split
  · exact Array.getElem?_setIfInBounds_ne ne
  · rfl

theorem fixed (b : Books) (w d : Nat) (q : State) : (write b w q d).size = q.size := by
  rw [write]
  split
  · exact Array.size_setIfInBounds ..
  · rfl

def changed (b : Books) (w d : Nat) (q : State) : Bool :=
  let i := key b w d
  (write b w q d)[i]? != q[i]?

theorem stable (b : Books) (w d : Nat) (q : State) :
    changed b w d q = false ↔ write b w q d = q := by
  simp only [changed,bne_eq_false_iff_eq]
  constructor
  · intro same
    apply Array.ext (fixed ..)
    intro i a c
    have eq : (write b w q d)[i]? = q[i]? := by
      by_cases equal : key b w d = i
      · rwa [← equal]
      · exact other _ _ _ _ equal
    rw [Array.getElem?_eq_getElem a,Array.getElem?_eq_getElem c] at eq
    exact Option.some.inj eq
  · intro eq
    rw [eq]

end RCompress.Deflate.Learned.Skyline.Bank
