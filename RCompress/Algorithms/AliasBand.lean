import RCompress.Algorithms.DirectPackets

namespace RCompress.Brotli.Encode

/-- A recent-distance basis has seven potential selectors, but at
    most one can produce any particular positive target. -/
def around (base first x d : Nat) : List Nat :=
  if d = x then [base]
  else if d < x then
    if x-d ≤ 3 then [first+2*(x-d-1)] else []
  else if d-x ≤ 3 then [first+2*(d-x-1)+1] else []

def aliasCodes (r : Recent) (d : Nat) :=
  around 0 4 r.last d ++ around 1 10 r.second d ++
  (if d = r.third then [2] else []) ++ (if d = r.fourth then [3] else [])

def aliases (mode : Config) (r : Recent) (d : Nat) :=
  (aliasCodes r d).map (fun k => Index.mk k 0) ++ [numeric mode.params d]

variable {d w k : Nat} {i : Index} {r : Recent} {mode : Config}

theorem one (base first x d : Nat) : (around base first x d).length ≤ 1 := by
  unfold around
  split
  · exact Nat.le_refl _
  · split <;> split <;> simp

theorem four (r : Recent) (d : Nat) : (aliasCodes r d).length ≤ 4 := by
  have := one 0 4 r.last d
  have := one 1 10 r.second d
  simp only [aliasCodes,List.length_append]
  split <;> split <;> simp only [List.length_singleton,List.length_nil] <;> omega

theorem around_iff {base first x : Nat} (pos : 0 < d) :
    k ∈ around base first x d ↔
      (k = base ∧ x = d) ∨ (k = first ∧ x-1 = d) ∨ (k = first+1 ∧ x+1 = d) ∨
      (k = first+2 ∧ x-2 = d) ∨ (k = first+3 ∧ x+2 = d) ∨
      (k = first+4 ∧ x-3 = d) ∨ (k = first+5 ∧ x+3 = d) := by
  unfold around
  split
  · simp;omega
  · split <;> split <;> simp <;> omega

theorem all_codes (pos : 0 < d) : k ∈ aliasCodes r d ↔ k < 16 ∧ r.short k = d := by
  have c : k ∈ (if d = r.third then [2] else []) ↔ k = 2 ∧ r.third = d := by
    split <;> simp <;> omega
  have f : k ∈ (if d = r.fourth then [3] else []) ↔ k = 3 ∧ r.fourth = d := by
    split <;> simp <;> omega
  rw [aliasCodes,List.mem_append,List.mem_append,List.mem_append,around_iff pos,around_iff pos,c,f]
  by_cases short : k < 16
  · have cases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨
        k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 := by omega
    rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp [Recent.short] <;> omega
  · omega

theorem alias_iff (width : legal w) (pos : 0 < d) (cap : d ≤ (normal w).size) :
    i ∈ aliases mode r d ↔ i.Valid mode.params r d := by
  rw [aliases,List.mem_append,List.mem_map,List.mem_singleton]
  constructor
  · rintro (⟨k,inSet,rfl⟩|rfl)
    · obtain ⟨valid,equal⟩ := (all_codes pos).mp inSet
      exact ⟨⟨Nat.lt_of_lt_of_le valid (Nat.le_trans (by decide : 16 ≤ 64) (extent mode).1),
        .inl rfl⟩,Nat.two_pow_pos _,by simp [Distances.resolve,valid,equal],pos⟩
    · exact (numeric_ok rfl pos (Nat.le_trans (Nat.le_trans cap (size_bound width)) (room mode)) r).1
  · intro yes
    by_cases short : i.code < 16
    · obtain ⟨_,extra,eq⟩ := Index.short yes short
      exact .inl ⟨_,(all_codes pos).mpr ⟨short,eq⟩,by rw [← extra]⟩
    · exact .inr (Index.unique yes (by omega)).symm

end RCompress.Brotli.Encode
