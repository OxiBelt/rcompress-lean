import RCompress.Formats.Brotli.Snapshots.Pages.ScaledStart

namespace RCompress.Brotli.Snapshots.Page
open Wire Wire.Narrow

namespace Ends

def Fields.get (a : Fields) (i : Nat) : Option Nat :=
  if i < a.count then
    let p := 8*a.units
    let h := a.readHeader (i/p)
    if h.2 = 0 then some 0
    else some (IndexBits.fetch a.data (8*h.1+h.2*(i%p)) h.2)
  else none

theorem atSlice {ss : List Narrow.Segment} {s : Narrow.Segment} {i j : Nat}
    (hit : ss[i]? = some s) (ok : s.stride*j + s.stride ≤ 8*s.bytes.size) :
    IndexBits.fetch (Narrow.join ss).toArray
      (8*(Narrow.join (ss.take i)).length+s.stride*j) s.stride = s.get j := by
  obtain ⟨h,rfl⟩ := List.getElem?_eq_some_iff.mp hit
  have partition : Narrow.join ss = Narrow.join (ss.take i) ++
      ss[i].bytes.toList ++ Narrow.join (ss.drop (i+1)) := by
    have part : ss = ss.take i ++ ss[i]::ss.drop (i+1) := by
      rw [←List.drop_eq_getElem_cons h,List.take_append_drop]
    conv => lhs; rw [part]
    simp only [Narrow.join,List.flatMap_append,List.flatMap_cons,List.append_assoc]
  rw [partition]
  exact Narrow.relocate _ _ _ _ _ ok

theorem inside {u : Nat} (pos : 0 < u) {xs : List Nat} {i : Nat} (h : i < xs.length) :
    (build u xs).get i = some xs[i] := by
  let p := 8*u
  let j := i/p
  let col := i%p
  let ys := chunk xs.toArray p j
  have here : ys[col]? = some xs[i] := by
    rw [show ys[col]? = xs[i]? from atWord (by unfold p;omega : 0 < p) _ _]
    exact List.getElem?_eq_getElem h
  obtain ⟨within,e⟩ := List.getElem?_eq_some_iff.mp here
  have page : (slabs p xs)[j]? = some (compress ys) := by
    rw [slabs,List.getElem?_map,atPage (valid h p)];rfl
  have eq := atSlice page (room within)
  rw [Narrow.at_index within,e] at eq
  change IndexBits.fetch (build u xs).data
    (8*(Narrow.join ((slabs p xs).take j)).length+Narrow.width ys*col) (Narrow.width ys) = _ at eq
  rw [Fields.get,ite_eq_left (show i < (build u xs).count from h)]
  dsimp only
  change (if ((build u xs).readHeader j).2 = 0 then some 0 else
    some (IndexBits.fetch (build u xs).data
      (8*((build u xs).readHeader j).1+((build u xs).readHeader j).2*col)
      ((build u xs).readHeader j).2)) = _
  have hdr : (build u xs).readHeader j =
      ((Narrow.join ((slabs p xs).take j)).length,Narrow.width ys) := header pos (valid h p)
  rw [hdr]
  dsimp only
  split
  next zero =>
    rw [zero] at eq
    have : xs[i] = 0 := eq.symm.trans (by simp [IndexBits.fetch,Nat.mod_one])
    rw [this]
  next => exact congrArg some eq

theorem read {u : Nat} (pos : 0 < u) (xs : List Nat) (i : Nat) :
    (build u xs).get i = xs[i]? := by
  by_cases h : i < xs.length
  · rw [inside pos h,List.getElem?_eq_getElem h]
  · rw [Fields.get,ite_eq_right (show ¬i < (build u xs).count from h),
      List.getElem?_eq_none (Nat.le_of_not_gt h)]

end Ends

end RCompress.Brotli.Snapshots.Page
