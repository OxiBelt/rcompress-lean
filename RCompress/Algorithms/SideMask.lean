import RCompress.Algorithms.PickExact

namespace RCompress.Adler.Recover

variable {h : Bytes} {n j : Nat}

theorem spot_lt (ok : j < h.length) : spot h j < h.length := by unfold spot;omega

theorem absent (ok : j < h.length) : peek (zeroAt h j) j = 0 := by
  have same : spot (zeroAt h j) j = spot h j := by simp [spot]
  rw [peek,same,zeroAt,put,List.getElem?_set_self (spot_lt ok)];rfl

theorem sameLength (ps : List Nat) (h : Bytes) : (ps.foldl zeroAt h).length = h.length := by
  induction ps generalizing h with
  | nil => rfl
  | cons a ps ih => rw [List.foldl_cons,ih,zero_size]

theorem cleared {ps : List Nat} (valid : ∀ i ∈ ps, i < h.length) (live : j < h.length) :
    peek (ps.foldl zeroAt h) j = if j ∈ ps then 0 else peek h j := by
  induction ps generalizing h with
  | nil => simp
  | cons i ps ih =>
    obtain ⟨hi,later⟩ := List.forall_mem_cons.mp valid
    rw [List.foldl_cons,ih (by simpa using later) (by simpa)]
    by_cases same : j = i
    · subst j;rw [absent hi];simp
    · have e : peek (zeroAt h i) j = peek h j := different hi live (Ne.symm same)
      simp [e,same]

def keep (js : List Nat) :=
  let ps := (choose js).positions
  js.filter fun i => i ∉ ps

theorem omits {js : List Nat} (unique : js.Nodup) (inRange : ∀ i ∈ js, i < n) :
    (keep js).length + (choose js).positions.length = js.length := by
  let removed := js.filter fun i => i ∈ (choose js).positions
  have forward : removed ⊆ (choose js).positions := by
    intro i mem;exact of_decide_eq_true (List.mem_filter.mp mem).2
  have back : (choose js).positions ⊆ removed := by
    intro i mem;exact List.mem_filter.mpr ⟨subset js mem,decide_eq_true mem⟩
  have both := Nat.le_antisymm
    ((unique.sublist List.filter_sublist).length_le_of_subset forward)
    ((Pattern.distinct ((fits js).live inRange)).1.length_le_of_subset back)
  have e := List.length_eq_countP_add_countP (fun i => decide (i ∉ (choose js).positions)) (l := js)
  rw [← both]
  simpa [List.countP_eq_length_filter,keep,removed] using e.symm

end RCompress.Adler.Recover
