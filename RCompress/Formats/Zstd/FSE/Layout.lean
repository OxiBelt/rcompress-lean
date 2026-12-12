import RCompress.Formats.Zstd.FSE.Allocation

namespace RCompress.Zstd.FSE

variable {log s : Nat} {ps : Distribution}

theorem mass_le (ps : Distribution) (s : Nat) :
    massAt ps s ≤ (ps.map Int.natAbs).sum := by
  induction ps generalizing s with
  | nil => simp [massAt]
  | cons x xs ih =>
    cases s with
    | zero => simp [massAt]
    | succ k =>
      change massAt xs k ≤ _
      rw [List.map_cons,List.sum_cons]
      exact Nat.le_trans (ih k) (Nat.le_add_left ..)

theorem nonempty_mass (ps : Distribution) (ok : 0 < (ps.filter (· != 0)).length) :
    0 < (ps.map Int.natAbs).sum := by
  induction ps with
  | nil => simp at ok
  | cons x xs ih =>
    rw [List.map_cons,List.sum_cons]
    by_cases e : x = 0
    · subst x
      have := ih (by simpa using ok)
      omega
    · omega

theorem strict_mass (ok : multiple ps) (s : Nat) :
    massAt ps s < (ps.map Int.natAbs).sum := by
  unfold multiple at ok
  induction ps generalizing s with
  | nil => simp at ok
  | cons x xs ih =>
    have tail : 0 < (xs.filter (· != 0)).length := by
      rw [List.filter_cons] at ok
      split at ok <;> (try simp only [List.length_cons] at ok) <;> omega
    have pos := nonempty_mass xs tail
    rw [List.map_cons,List.sum_cons]
    cases s with
    | zero =>
      change x.natAbs < _
      omega
    | succ k =>
      change massAt xs k < _
      by_cases e : x = 0
      · subst x
        have := ih (by simpa using ok) k
        omega
      · have := mass_le xs k
        omega

/-- State numbers having symbol s in a prefix of the ordered cells. -/
def positions (ss : List Nat) (s n : Nat) :=
  (List.range n).filter fun i => ss[i]? == some s

theorem positions_spec (ss : List Nat) (s n : Nat) (bound : n ≤ ss.length) :
    (positions ss s n).length = (ss.take n).count s ∧
    ∀ i x, (positions ss s n)[i]? = some x →
      ss[x]? = some s ∧ (ss.take x).count s = i := by
  induction n with
  | zero => simp [positions]
  | succ n ih =>
    have lt : n < ss.length := bound
    obtain ⟨len, rank⟩ := ih (Nat.le_of_lt lt)
    by_cases e : ss[n] = s
    · have eq : positions ss s (n+1) = positions ss s n ++ [n] := by
        simp [positions,List.range_succ, List.getElem?_eq_getElem lt,e]
      rw [eq, List.length_append, len, List.take_succ_eq_append_getElem lt,e]
      refine ⟨by simp, ?_⟩
      intro i x hx
      by_cases small : i < (positions ss s n).length
      · rw [List.getElem?_append_left small] at hx
        exact rank i x hx
      · rw [List.getElem?_append_right (by omega)] at hx
        have hit := (List.getElem?_eq_some_iff.mp hx).choose
        simp only [List.length_singleton] at hit
        have same : i = (positions ss s n).length := by omega
        simp [same] at hx
        subst x
        exact ⟨by rw [List.getElem?_eq_getElem lt,e], len.symm.trans same.symm⟩
    · have eq : positions ss s (n+1) = positions ss s n := by
        simp [positions,List.range_succ,List.getElem?_eq_getElem lt,e]
      rw [eq, List.take_succ_eq_append_getElem lt]
      exact ⟨by rw [len,List.count_append]; simp [e],rank⟩

theorem built_at (valid : 4 ≤ log) (ok : Fits (2^log) ps) {i : Nat}
    (atI : (symbols log ps).toList[i]? = some s) :
    (build log ps).cells[i]? =
      some ⟨s,(Split.normalized log (massAt ps s)).span
        (((symbols log ps).toList.take i).count s)⟩ := by
  have pos := List.count_pos_iff.mpr (List.mem_of_getElem? atI)
  rw [symbols_count valid ok] at pos
  have bound : s < ps.length := by
    by_cases e : s < ps.length
    · exact e
    · simp [massAt,List.getElem?_eq_none (Nat.le_of_not_gt e)] at pos
  let m := (ps.map Int.natAbs).toArray
  have len : m.size = ps.length := by simp [m]
  have lt : s < (Array.replicate m.size 0).size := by simpa [len] using bound
  have e := decorate_at log m _ atI lt
  change (decorate log m (Array.replicate m.size 0) (symbols log ps).toList).toArray[i]? = _
  rw [List.getElem?_toArray,e]
  have get : m[s]?.getD 0 = massAt ps s := by
    simp [massAt,m,List.getElem?_eq_getElem bound]
  have zero : (Array.replicate m.size 0)[s]?.getD 0 = 0 := by
    rw [Array.getElem?_replicate,ite_eq_left (show s < m.size by omega)]
    rfl
  simp only [shape,zero,Nat.zero_add,get]

theorem built_source (valid : 4 ≤ log) (ok : Fits (2^log) ps) (s : Nat) :
    (build log ps).source s = positions (symbols log ps).toList s (2^log) := by
  rw [Table.source,build_size,positions]
  apply List.filter_congr
  intro i hi
  have bound : i < (symbols log ps).toList.length := by
    simpa [symbols,scatter_size] using List.mem_range.mp hi
  have atI := List.getElem?_eq_getElem bound
  rw [built_at valid ok atI,atI]
  rfl

theorem built_layout (valid : 4 ≤ log) (ok : Fits (2^log) ps)
    (pos : 0 < massAt ps s) (lt : massAt ps s < 2^log) :
    (build log ps).Layout s := by
  let ss := (symbols log ps).toList
  have length : ss.length = 2^log := by simp [ss,symbols,scatter_size]
  obtain ⟨len,rank⟩ := positions_spec ss s (2^log) (by omega)
  rw [List.take_of_length_le (by omega)] at len
  have count : ((build log ps).source s).length = massAt ps s := by
    rw [built_source valid ok,len,symbols_count valid ok]
  refine ⟨by omega,show ((build log ps).source s).length < 2^log by omega,?_⟩
  intro i _ x atI
  rw [built_source valid ok] at atI
  obtain ⟨mem,idx⟩ := rank _ _ atI
  rw [built_at valid ok mem, show ((symbols log ps).toList.take x).count s = i from idx,
    Table.split, count]
  rfl

theorem description_layout {maxLog symbols : Nat} {d : Description} {xs : Bytes}
    (ok : DescriptionSpec maxLog symbols d xs) (pos : 0 < massAt d.weights s) :
    (build d.log d.weights).Layout s := by
  obtain ⟨_,_,_,_,lo,_,_,multi,spec,_⟩ := ok
  have lt := strict_mass multi s
  rw [spec.mass] at lt
  exact built_layout (by omega) spec.fits pos lt

end RCompress.Zstd.FSE
