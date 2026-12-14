import RCompress.Algorithms.SideKeys

namespace RCompress.Adler.Recover

theorem determined {h g : Bytes} (len : h.length = g.length)
    (each : ∀ j, j < h.length → peek h j = peek g j) : h = g := by
  apply List.reverse_inj.mp
  apply List.ext_getElem
  · simp [len]
  intro i l r
  have a : i < h.length := by simpa using l
  have b : i < g.length := by simpa using r
  have v := each i a
  rwa [atEnd a,atEnd b,List.getElem?_eq_getElem l,List.getElem?_eq_getElem r] at v

variable {js : List Nat} {h : Bytes}

theorem retained (range : ∀ j ∈ js, j < h.length) :
    subsetBytes js h = (keep js).map (peek h) := by
  apply List.map_congr_left
  intro j mem
  have pos := range j ((List.mem_filter.mp mem).1)
  rw [List.getElem?_toArray,atEnd pos]

theorem restoresMask (unique : js.Nodup) (range : ∀ j ∈ js, j < h.length)
    (stored : Sparse h js) :
    place h.length (keep js) (subsetBytes js h) = (choose js).mask h := by
  let z := place h.length (keep js) (subsetBytes js h)
  have len : z.length = h.length := lengthPlace ..
  have bytes : (subsetBytes js h).length = (keep js).length := by
    rw [retained range,List.length_map]
  have small : ∀ j ∈ keep js, j < h.length := fun j mem => range j ((List.mem_filter.mp mem).1)
  have erased := (Pattern.distinct ((fits js).live range)).2.2
  apply determined (len.trans (mask_len (choose js) h).symm)
  intro i hi
  have valid : i < h.length := Nat.lt_of_lt_of_eq hi len
  rw [Pattern.mask,cleared erased valid]
  by_cases key : i ∈ keep js
  · obtain ⟨_,away⟩ := List.mem_filter.mp key
    rw [ite_eq_right (of_decide_eq_true away)]
    have eq := readPlace (unique.sublist (by exact List.filter_sublist : (keep js).Sublist js)) bytes small
    exact List.map_inj_left.mp (eq.trans (retained range)) _ key
  · have e := blank h.length (keep js) (subsetBytes js h) i hi key
    rw [e]
    split
    next => rfl
    next missing =>
      have unused : i ∉ js := fun mem => key (List.mem_filter.mpr ⟨mem,decide_eq_true missing⟩)
      exact (stored _ valid unused).symm

theorem recover (unique : js.Nodup) (range : ∀ j ∈ js, j < h.length)
    (stored : Sparse h js) :
    (choose js).patch (place h.length (keep js) (subsetBytes js h)) (digest h) = h := by
  rw [restoresMask unique range stored,restore range]

end RCompress.Adler.Recover
