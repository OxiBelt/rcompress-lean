import RCompress.Core.Ring

namespace RCompress.LZ.Ring

def retained (s : Ring) := (List.range s.used).map (fun j => s.read (s.used-j))

def commit (s : Ring) (xs : Array UInt8) : Ring :=
  let w := s.cells.size
  if w ≤ xs.size then ⟨xs.extract (xs.size-w) xs.size,0,w⟩
  else xs.foldl put s

variable {s : Ring} {w : Nat} {h : Bytes}

theorem Holds.retained (ok : Holds s w h) : s.retained = retain w h := by
  unfold Ring.retained
  apply List.ext_getElem
  · simp [ok.used]
  intro i left right
  simp only [List.length_map,List.length_range] at left
  rw [List.getElem_map,List.getElem_range,ok.lookup _ (by omega) (by omega)]
  have := ok.used
  rw [List.getElem?_eq_getElem (by omega : h.length-(s.used-i) < h.length),Option.getD_some]
  simp only [retain,List.getElem_drop]
  congr 1;omega

theorem Holds.commit (ok : Holds s w h) (xs : Array UInt8) :
    Holds (s.commit xs) w (h++xs.toList) := by
  rw [Ring.commit]
  rw [ok.capacity]
  split
  next big =>
    have len : (xs.extract (xs.size-w) xs.size).size = w := by simp;omega
    refine ⟨len,by dsimp;omega,by simp;omega,?_⟩
    intro d pos le
    change d ≤ w at le
    simp only [read,len,loc,show ¬d ≤ 0 by omega,↓reduceIte,Nat.zero_add,
      Array.getElem?_extract,List.length_append,Array.length_toList]
    rw [ite_eq_left (by omega),List.getElem?_append_right (by omega),Array.getElem?_toList]
    rw [show xs.size-w+(w-d) = h.length+xs.size-d-h.length by omega]
  next =>
    have prev := ok.load xs.toList
    rwa [Ring.load,Array.foldl_toList] at prev

theorem commit_retain (s : Ring) (xs : Array UInt8) (o : Holds s w h) :
    (s.commit xs).retained = retain w (h++xs.toList) := (o.commit xs).retained

end RCompress.LZ.Ring
