import RCompress.Formats.Zstd.FSE.LiveIndex

namespace RCompress.Zstd.FSE.Compact

variable {log i j m n : Nat} {ps : Distribution}

theorem indices (ps : Distribution) (f : Nat → Nat)
    (ok : ∀ i, f (m+i) = original n ps i) :
    tickets ps n = (tickets (strip ps) m).map f ∧
    reserves ps n = (reserves (strip ps) m).map f := by
  induction ps generalizing m n with
  | nil => exact ⟨rfl,rfl⟩
  | cons x ps ih =>
    by_cases zero : x = 0
    · subst x
      have next := ih (m := m) (n := n+1) ok
      rw [tickets_cons,reserves_cons]
      simpa [strip] using next
    · have start : f m = n := by simpa [original,zero] using ok 0
      have tail : ∀ i, f (m+1+i) = original (n+1) ps i := by
        intro i
        rw [show m+1+i = m+(i+1) by omega,ok,original,ite_eq_right zero,ite_eq_right (by omega :
          i+1 ≠ 0),Nat.add_sub_cancel]
      have rest := ih tail
      have shape : strip (x::ps) = x :: strip ps := by simp [strip,zero]
      rw [shape,tickets_cons,tickets_cons,reserves_cons,reserves_cons,
        rest.1,rest.2,List.map_append,List.map_append,List.map_replicate,start]
      split <;> simp [start]

theorem columns (ps : Distribution) :
    regular ps = (regular (strip ps)).map (original 0 ps) ∧
    rare ps = (rare (strip ps)).map (original 0 ps) :=
  indices (m := 0) (n := 0) ps _ (by simp)

theorem renamed (log : Nat) (ps : Distribution) :
    placements log ps =
      (placements log (strip ps)).map (Prod.map id (original 0 ps)) := by
  simp only [placements,(columns ps).1,(columns ps).2,List.length_map,List.zip_map_right,List.map_append]

theorem label (valid : 4 ≤ log) (ok : Fits (2^log) ps) :
    (symbols log ps).toList = (symbols log (strip ps)).toList.map (original 0 ps) := by
  apply List.ext_getElem?
  intro i
  rw [List.getElem?_map]
  by_cases inside : i < 2^log
  · have p := placement_perm valid (fit ok)
    obtain ⟨⟨a,s⟩,mem,eq⟩ := List.mem_map.mp (p.mem_iff.mpr (List.mem_range.mpr inside))
    change a = i at eq;subst a
    have old := p.nodup_iff.mpr List.nodup_range
    have new := (placement_perm valid ok).nodup_iff.mpr List.nodup_range
    have member : (i,original 0 ps s) ∈ placements log ps := by
      rw [renamed];exact List.mem_map.mpr ⟨(i,s),mem,rfl⟩
    rw [Array.getElem?_toList,Array.getElem?_toList,symbols,symbols,
      scatter_hit old mem (by simpa using inside),scatter_hit new member (by simpa using inside)]
    rfl
  · rw [List.getElem?_eq_none (by simp [symbols,scatter_size];omega),
      List.getElem?_eq_none (by simp [symbols,scatter_size];omega)];rfl

theorem count (xs : List Nat) (s : Nat) :
    (xs.map (original 0 ps)).count (original 0 ps s) = xs.count s := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases same : x = s
    · subst x;simp [ih]
    have diff : original 0 ps x ≠ original 0 ps s := by
      rcases Nat.lt_or_gt_of_ne same with lt|gt
      · exact Nat.ne_of_lt (order _ _ lt)
      · exact Nat.ne_of_gt (order _ _ gt)
    simp [ih,diff,same]

end RCompress.Zstd.FSE.Compact
