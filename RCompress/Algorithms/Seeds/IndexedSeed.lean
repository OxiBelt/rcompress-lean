import RCompress.Algorithms.Seeds.PaddedInitial

namespace RCompress.LZ.Seed

/-- One output per slot in index order. The natural subtraction selects
    the suffix even when the history is shorter than the window. -/
def slots (w : Nat) (a : Array UInt8) :=
  Array.ofFn (fun i : Fin w => if live : i.val < min w a.size
    then a[a.size-w+i.val]'(by omega) else 0)

def build (w : Nat) (a : Array UInt8) : Ring :=
  if a.size = w then Ring.wrap a
  else ⟨slots w a,if a.size < w then a.size else 0,min w a.size⟩

theorem made (w : Nat) (a : Array UInt8) :
    (slots w a).toList = (recent w a).toList ++ List.replicate (w-min w a.size) 0 := by
  apply List.ext_getElem?
  intro i
  rw [Array.getElem?_toList,slots,Array.getElem?_ofFn]
  by_cases inside : i < min w a.size
  · rw [List.getElem?_append_left (by simpa [extent]),Array.getElem?_toList,translate,
      Array.getElem?_eq_getElem (by omega),dite_eq_left (by omega)]
    simp [inside]
  · rw [List.getElem?_append_right (by simp [extent];omega),List.getElem?_replicate,
      Array.length_toList,extent]
    split
    · simp [show i-min w a.size < w-min w a.size by omega]
    · simp [show ¬ i-min w a.size < w-min w a.size by omega]

theorem buildEq (w : Nat) (a : Array UInt8) : build w a = fixed w a := by
  have repr := representation (a := recent w a) (w := w) (by rw [extent];omega)
  rw [extent] at repr
  by_cases eq : a.size = w
  · simp [build,fixed,recent,padded,eq]
  · rw [build,ite_eq_right eq,fixed]
    obtain ⟨cells,used,cursor⟩ := repr
    have turn : (if a.size < w then a.size else 0) = (padded w (recent w a)).cursor := by
      rw [cursor]
      split <;> split <;> omega
    rw [Array.toList_inj.mp ((made w a).trans cells.symm),← used,turn]

end RCompress.LZ.Seed
