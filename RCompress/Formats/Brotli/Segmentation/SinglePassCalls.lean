import RCompress.Formats.Brotli.Segmentation.FermentLane
import RCompress.Formats.Brotli.Segmentation.UniqueReadback

namespace RCompress.Brotli.Segment

namespace Lane

namespace Pieces

def update (every : Bool) (bits : Array Bool) (widths : Array Nat) (i : Nat) :=
  let j := anchor bits i
  edit (decide (j = 0) || every) (widths[j]?.getD 0) (i-j)

def patch (every : Bool) (xs : Bytes) :=
  let bits := (prefixFlags .ferment 0 xs).toArray
  let widths := (xs.map Rewrite.ferment.unit).toArray
  xs.zipIdx.map fun (x,i) => update every bits widths i x

theorem byte {xs : Bytes} {i : Nat} (valid : i < xs.length) (every : Bool) :
    (patch every xs)[i]? = (applyUnits .ferment every xs)[i]? := by
  obtain ⟨a,p,r,eq,ok,own,le,hit⟩ := describes .ferment every true xs i valid
  have position := own.before
  have rest : xs[i]? = p[i-a.length]? := by
    rw [eq,List.getElem?_append_right position,List.getElem?_append_left (by omega)]
  have first : (xs.map Rewrite.ferment.unit)[a.length]?.getD 0 = amount .ferment p := by
    rw [eq,List.getElem?_map,List.getElem?_append_right (Nat.le_refl _),Nat.sub_self]
    cases p with
    | nil => exact (ok.size.1 rfl).elim
    | cons => rfl
  rw [List.getElem?_map] at first
  simp only [walk,Bool.true_or,↓reduceIte,Bool.true_and] at hit
  rw [hit,touch ok.size (by omega)]
  simp only [patch,maskEq .ferment xs (widthPos _),List.getElem?_map,List.getElem?_zipIdx,
    update,anchor_eq,nearest own,List.getElem?_toArray,first,rest,Option.map_map,
    Nat.zero_add,Function.comp_def]

theorem patchEq (every : Bool) (xs : Bytes) :
    patch every xs = applyUnits .ferment every xs := by
  apply List.ext_getElem
  · simp [patch,units_length]
  · intro i h k
    have m := byte (xs := xs) (i := i) (by simpa [patch] using h) every
    rw [List.getElem?_eq_getElem h,List.getElem?_eq_getElem k] at m
    exact Option.some.inj m

def mixed : Engine
  | .ferment,every,xs => patch every xs
  | .shift n,every,xs => shuffled (.shift n) every xs

theorem optimized : Correct mixed := by
  intro op every xs
  cases op with
  | ferment => exact patchEq every xs
  | shift n => exact same (.shift n) every xs

theorem fullStream : decodeWith (Lane.command mixed) = decode := streamEq optimized

theorem fullShared : Lane.shared mixed = Shared.decompress := sharedEq optimized

end Pieces

end Lane

end RCompress.Brotli.Segment
