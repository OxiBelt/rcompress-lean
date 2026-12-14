import RCompress.Prefix.BandDirectory
import RCompress.Cost.NarrowBill

namespace RCompress.PrefixCode.Threshold.Slice.Packed
open Wire Narrow

def compact (t : Directory) := flatten (segments t)

def access (t : Flat) (B j b x : Nat) : Nat :=
  if x ≤ 1 then x
  else if j = 9 then x
  else if j = 8 then ramp b x
  else t.lookup (atLevel j + (x-2)) (b - lo B j x)

variable {B w j b x : Nat} {t : Flat}

theorem offsets (c : Cache.Cache) (B w : Nat) (early : j < 8) :
    (segments ((table (make c B w)).extract 0 j)).length = atLevel j := by
  rw [segments,List.length_flatMap]
  simp only [Array.toList_extract,List.extract_eq_take_drop,Nat.sub_zero,List.drop_zero,
    table,Array.toList_map,make,← List.map_take,List.take_range,
    Nat.min_eq_left (Nat.le_of_lt early),List.map_map,Function.comp_def,
    Array.length_toList,Array.size_map,makeRow,List.size_toArray,List.length_map,List.length_range]
  exact first_band (j := j) (by omega)

theorem extent {xs : Array (BitVec w)} {i : Nat} (live : i < xs.size) :
    (bandOf xs).stride*i+(bandOf xs).stride ≤ 8*(bandOf xs).bytes.size := by
  have le := Nat.mul_le_mul_left (Narrow.width (values xs)) live
  rw [Nat.mul_succ] at le
  rw [bandOf,Narrow.length,show (values xs).length = xs.size by simp [values]]
  change Narrow.width (values xs)*i+Narrow.width (values xs) ≤ _
  omega

theorem accurate (cap : Covers B w) (ok : compact (table (direct B w 8)) = some t) :
    Correct B (access t B) := by
  refine ⟨cap.1,?_⟩
  intro j b x level live
  rw [← lookup_eq cap level live]
  by_cases small : x ≤ 1
  · simp [access,lookup,small]
  by_cases early : j < 8
  · have high := limit cap.1 early live
    have idx : x-2 < ceiling j-1 := by omega
    have slot := index (by omega : 0 < x) live
    rw [direct_eq cap] at ok ⊢
    let c := Cache.build 10
    let row := (makeRow c B w j).map bandOf
    let xs := band c B w j x
    have r : (table (make c B w))[j]? = some row := by
      simp [table,make,early,row]
    have item : row[x-2]? = some (bandOf xs) := by
      simp [row,makeRow,idx,xs,show x-2+2 = x by omega]
    have mem := segment_index r item (offsets _ _ _ early)
    have hit := recover (ss := segments (table (make c B w))) ok mem
      (extent (i := b-lo B j x) (by simpa [xs,band] using slot))
    change access t B j b x = lookup (table (make c B w)) B j b x
    simp only [access,lookup,small,show j ≠ 9 by omega,show j ≠ 8 by omega,↓reduceIte,
      r,item,Option.getD_some,hit]
  · rcases show j = 8 ∨ j = 9 by omega with rfl|rfl <;> simp [access,lookup]

theorem cost {d : Directory} (packed : compact d = some t) :
    t.directory.size + t.data.size = payload d := by
  simp only [compact,flatten] at packed
  split at packed
  next =>
    cases packed
    rw [List.size_toArray,List.size_toArray,length_addresses,segments,
      List.length_flatMap,join,List.length_flatMap]
    have concat (ls : List (Array Segment)) :
        (ls.flatMap (fun a => a.toList.map (fun s => s.bytes.size))).sum =
        (ls.map (fun a => (a.toList.map (fun s => s.bytes.size)).sum)).sum := by
      induction ls <;> simp [*]
    simp [List.map_flatMap,payload,bytes,entries,Nat.add_comm,concat]
  next => contradiction

end RCompress.PrefixCode.Threshold.Slice.Packed
