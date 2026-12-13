import RCompress.Core.RingCommit

namespace RCompress.LZ.Ring

/-- The initial array is empty. Before the first rotation its entries
    are in source order. After the ceiling is reached use cyclic writes. -/
def Growing (s : Ring) (w : Nat) (h : Bytes) :=
  s.Holds (min w h.length) h ∧ (h.length < w → s.cells.toList = h)

def wrap (xs : Array UInt8) : Ring := ⟨xs,0,xs.size⟩

def grow (s : Ring) (w : Nat) (xs : Array UInt8) :=
  if w ≤ xs.size then wrap (xs.extract (xs.size-w) xs.size)
  else if s.cells.size = w then s.commit xs
  else if s.cells.size+xs.size ≤ w then wrap (s.cells ++ xs)
  else wrap (s.cells.extract (s.cells.size+xs.size-w) s.cells.size ++ xs)

variable {s : Ring} {w : Nat} {h : Bytes} {xs : Array UInt8}

theorem packed (same : xs.toList = retain w h) : (wrap xs).Growing w h := by
  have len := congrArg List.length same
  rw [Array.length_toList,retain_length] at len
  refine ⟨⟨len,by simp [wrap];omega,?_,?_⟩,?_⟩
  · simp [wrap,len]
  · intro d pos small
    change d ≤ xs.size at small
    rw [read,wrap]
    simp only [loc,show ¬d ≤ 0 by omega,↓reduceIte,Nat.zero_add,
      ← Array.getElem?_toList,same,retain,List.getElem?_drop]
    rw [show h.length-w+(xs.size-d) = h.length-d by omega]
  · intro short
    simpa [wrap,retain,Nat.sub_eq_zero_of_le (Nat.le_of_lt short)] using same

theorem blank (w : Nat) : (create 0).Growing w [] := by
  simpa [create,wrap] using packed (w := w) (h := []) (xs := #[]) (by simp [retain])

theorem clipped (a : Array UInt8) (k : Nat) :
    (a.extract k a.size).toList = a.toList.drop k := by
  rw [Array.toList_extract,List.extract_eq_take_drop,List.take_of_length_le]
  simp

theorem Growing.extend (ok : s.Growing w h) (xs : Array UInt8) :
    (s.grow w xs).Growing w (h ++ xs.toList) := by
  obtain ⟨state,short⟩ := ok
  have size := state.capacity
  rw [grow]
  split
  next big =>
    apply packed
    rw [clipped,retain,List.length_append,Array.length_toList (xs := xs),
      show h.length+xs.size-w = h.length+(xs.size-w) by omega,
      ← List.drop_drop,List.drop_left]
  split
  next full =>
    have le : w ≤ h.length := by omega
    have filled : s.Holds w h := by rwa [Nat.min_eq_left le] at state
    rw [Growing,List.length_append,Array.length_toList (xs := xs),Nat.min_eq_left (by omega)]
    exact ⟨filled.commit xs,by intro;omega⟩
  next grow =>
    have before := short (by omega)
    have len : s.cells.size = h.length := by omega
    split
    next fits =>
      apply packed
      rw [Array.toList_append,before,retain,List.length_append,Array.length_toList (xs := xs),
        Nat.sub_eq_zero_of_le (by omega)]
      simp
    next turn =>
      apply packed
      rw [Array.toList_append,clipped,before,retain,List.length_append,Array.length_toList (xs := xs),len,
        List.drop_append_of_le_length (by omega : h.length+xs.size-w ≤ h.length)]

end RCompress.LZ.Ring
