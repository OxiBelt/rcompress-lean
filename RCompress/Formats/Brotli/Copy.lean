import RCompress.Formats.Brotli.Sources

namespace RCompress.Brotli
open LZ

variable {e : Environment} {h result : History} {v : Reference} {k : Nat}

theorem CopySpec.grows (spec : CopySpec e h v result) : h.bytes.size ≤ result.bytes.size := by
  cases spec with
  | localCopy _ _ _ eq | shared _ _ _ _ _ eq =>
    have len := congrArg List.length eq
    simp only [Array.length_toList,List.length_append] at len
    simp only
    omega
  | transformed => simp [History.put]

theorem copy_sound (got : copy e h v k = some result) :
    CopySpec e h v result ∧ result.bytes.size ≤ h.bytes.size + k := by
  simp only [copy] at got
  split at got
  next => contradiction
  next pos =>
    split at got
    next inLZ =>
      split at got
      next budget =>
        simp only [Option.pure_def] at got
        split at got
        next localBound =>
          cases got
          have avail : v.distance ≤ h.bytes.toList.length := by
            rw [Array.length_toList];exact Nat.le_trans localBound (Nat.min_le_right ..)
          refine ⟨.localCopy localBound (scalar_spec (Nat.pos_of_ne_zero pos) avail)
            (scalar_length _ _ v.length) (appendCopy_list ..),?_⟩
          simp [appendCopy_size,budget]
        next external =>
          cases got
          let j := v.distance - h.available e.window
          have off : 0 < j := Nat.sub_pos_of_lt (Nat.lt_of_not_ge external)
          have limit : j ≤ e.sources.lz.size := by unfold j; omega
          have d : v.distance = h.available e.window + j := (Nat.add_sub_of_le (by omega)).symm
          let start := h.bytes.toList ++ dictionaryHead e.sources.lz j v.length
          have valid : v.length ≤ j ∨ LZ.Copy start v.distance (scalar start v.distance (v.length-j)) := by
            by_cases short : v.length ≤ j
            · exact .inl short
            · apply Or.inr
              apply scalar_spec (Nat.pos_of_ne_zero pos)
              unfold start
              rw [List.length_append,Array.length_toList,head_size _ limit]
              have le : h.available e.window ≤ h.bytes.size := Nat.min_le_right ..
              omega
          refine ⟨.shared off limit d valid (scalar_length ..) (dictionary_replay ..),?_⟩
          change (fromDictionary e.sources.lz h.bytes v.distance j v.length).size ≤ _
          have len := congrArg List.length (dictionary_replay e.sources.lz h.bytes v.distance j v.length)
          simp only [Array.length_toList,List.length_append,head_size _ limit,scalar_length] at len
          omega
      next => contradiction
    next beyond =>
      split at got
      next range =>
        obtain ⟨dicts,select,more⟩ := Option.bind_eq_some_iff.mp got
        obtain ⟨word,find,done⟩ := Option.bind_eq_some_iff.mp more
        split at done
        next bound =>
          cases done
          exact ⟨.transformed (Nat.lt_of_not_ge beyond) range.1 range.2 select (lookup_iff.mp find),
            by simp [History.put,bound]⟩
        next => contradiction
      next => contradiction

theorem CopySpec.complete (spec : CopySpec e h v result)
    (limit : result.bytes.size ≤ h.bytes.size + k) : copy e h v k = some result := by
  cases spec with
  | @localCopy out buf inside ok size eq =>
    have len := congrArg List.length eq
    simp only [Array.length_toList,List.length_append,size] at len
    have ref : appendCopy h.bytes v.distance v.length = buf := by
      rw [← Array.toList_inj,appendCopy_list,eq,← size,← ok.unique]
    have budget : v.length ≤ k := by simp only at limit;omega
    have le := Nat.le_trans inside (Nat.le_add_right _ e.sources.lz.size)
    simp only [copy,Nat.ne_of_gt ok.1,↓reduceIte,le,budget,inside,ref,Option.pure_def]
  | @shared j out buf off bound d cond size eq =>
    have len := congrArg List.length eq
    simp only [Array.length_toList,List.length_append,head_size _ bound,size] at len
    have budget : v.length ≤ k := by simp only at limit;omega
    have back : out = scalar (h.bytes.toList ++ dictionaryHead e.sources.lz j v.length)
        v.distance (v.length-j) := by
      rcases cond with short | ok
      · rw [Nat.sub_eq_zero_of_le short] at size ⊢
        rw [List.length_eq_zero_iff.mp size];rfl
      · rw [← size];exact ok.unique
    have ref : fromDictionary e.sources.lz h.bytes v.distance j v.length = buf := by
      rw [← Array.toList_inj,dictionary_replay,eq,back]
    have pos : v.distance ≠ 0 := by omega
    have le : v.distance ≤ h.available e.window + e.sources.lz.size := by omega
    have far : ¬v.distance ≤ h.available e.window := by omega
    have index : v.distance - h.available e.window = j := by omega
    simp only [copy,pos,↓reduceIte,le,budget,far,index,ref,Option.pure_def]
  | @transformed ds word beyond low high select valid =>
    have budget : word.length ≤ k := by simpa [History.put] using limit
    simp only [copy,show v.distance ≠ 0 by omega,↓reduceIte,Nat.not_le_of_gt beyond,
      low,high,true_and,select,Option.bind_eq_bind,Option.bind_some,lookup_iff.mpr valid,
      budget,Option.pure_def]

theorem copy_iff : copy e h v k = some result ↔
    CopySpec e h v result ∧ result.bytes.size ≤ h.bytes.size + k :=
  ⟨copy_sound,fun ⟨valid,le⟩ => valid.complete le⟩

end RCompress.Brotli
