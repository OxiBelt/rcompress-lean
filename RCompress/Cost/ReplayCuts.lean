import RCompress.Cost.CutSearch

namespace RCompress.Cuts.Machine
variable {α : Type}

/-- Same probes as binary search. Charge a fresh delivery from byte
    zero for each query while retaining the offset of the current view. -/
def restartBytes (m : Machine α) (s : α) (xs : Bytes) (offset : Nat) :=
  if xs = [] then 0
  else
    let mid := pivot xs.length
    let c := m.feed s (xs.take mid)
    offset+mid + if m.hit c then restartBytes m s (xs.take (mid-1)) offset
      else restartBytes m c (xs.drop mid) (offset+mid)
termination_by xs.length
decreasing_by
  all_goals
    have : 0 < xs.length := List.length_pos_iff.mpr (by assumption)
    simp only [List.length_take,List.length_drop,pivot]
    omega

theorem restart_lower (m : Machine α) (s : α) (xs : Bytes) (offset : Nat) :
    (m.search s xs).bytes + offset*(m.search s xs).tests ≤ m.restartBytes s xs offset := by
  rw [search,restartBytes]
  split
  · simp
  next ne =>
    have := List.length_pos_iff.mpr ne
    simp only
    split
    · have h := restart_lower m s (xs.take (pivot xs.length-1)) offset
      simp only [Answer.step,Nat.mul_succ]
      omega
    · let next := m.feed s (xs.take (pivot xs.length))
      have h := restart_lower m next (xs.drop (pivot xs.length)) (offset+pivot xs.length)
      have le := Nat.mul_le_mul_right (m.search next (xs.drop (pivot xs.length))).tests
        (Nat.le_add_right offset (pivot xs.length))
      unfold next at h le
      simp only [Answer.step,Nat.mul_succ]
      omega
termination_by xs.length
decreasing_by all_goals simp [pivot];omega

theorem no_more_traffic (m : Machine α) (s : α) (xs : Bytes) :
    (m.search s xs).bytes ≤ m.restartBytes s xs 0 := by
  simpa using restart_lower m s xs 0

/-- A transparent linear oracle, including the one-past-end case. -/
def linear (m : Machine α) (s : α) (xs : Bytes) :=
  ((List.range xs.length).find? (fun j => m.check s xs (j+1))).getD xs.length + 1

theorem linear_eq (m : Machine α) (s : α) (xs : Bytes) :
    m.linear s xs = (m.search s xs).index := by
  obtain ⟨pos,le,criterion⟩ := m.search_exact s xs
  rw [linear]
  cases hit : (List.range xs.length).find? (fun j => m.check s xs (j+1)) with
  | none =>
    have all := List.find?_eq_none.mp hit
    simp only [Option.getD_none]
    by_cases possible : (m.search s xs).index ≤ xs.length
    · have trueAt := (criterion _ pos possible).mpr (Nat.le_refl _)
      have bad := all ((m.search s xs).index-1) (List.mem_range.mpr (by omega))
      rw [Nat.sub_add_cancel pos] at bad
      contradiction
    · omega
  | some i =>
    obtain ⟨yes,a,b,eq,earlier⟩ := List.find?_eq_some_iff_append.mp hit
    have inRange := List.mem_range.mp (List.mem_of_find?_eq_some hit)
    have upper := (criterion _ (by omega : 0 < i+1) inRange).mp yes
    simp only [Option.getD_some]
    by_cases shorter : (m.search s xs).index ≤ i
    · have enough : a.length < (List.range xs.length).length := by
        rw [eq,List.length_append,List.length_cons];omega
      have idx := List.getElem_range enough
      have atIndex : (List.range xs.length)[a.length]? = some i := by
        rw [eq,List.getElem?_append_right (Nat.le_refl a.length),Nat.sub_self];rfl
      rw [List.getElem?_eq_getElem enough,idx] at atIndex
      have len := Option.some.inj atIndex
      let j := (m.search s xs).index-1
      have jlt : j < a.length := by unfold j;omega
      have mem : j ∈ a := by
        have posn : j < (List.range xs.length).length := Nat.lt_trans jlt enough
        have got := List.getElem?_eq_getElem posn
        rw [List.getElem_range posn,eq,List.getElem?_append_left jlt] at got
        exact List.mem_of_getElem? got
      have bad := earlier _ mem
      have trueAt := (criterion (j+1) (by omega) (by omega)).mpr (by unfold j;omega)
      simp [trueAt] at bad
    · omega

end RCompress.Cuts.Machine
