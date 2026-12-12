import RCompress.Algorithms.CutSearch

namespace RCompress.Cuts
variable {α : Type}

/-- Count bytes supplied to the transition function. This excludes
    re-reading any already buffered suffix and state-copy costs. -/
theorem Machine.traffic (m : Machine α) (s : α) (xs : Bytes) :
    (m.search s xs).index ≤ (m.search s xs).bytes+1 ∧ (m.search s xs).bytes ≤ xs.length := by
  rw [Machine.search]
  split
  next e => subst xs;exact ⟨Nat.le_refl _,Nat.le_refl _⟩
  next ne =>
    have := List.length_pos_iff.mpr ne
    dsimp only
    split
    · have b := m.traffic s (xs.take (pivot xs.length-1))
      rw [List.length_take] at b
      simp only [Answer.step]
      unfold pivot at *
      omega
    · have b := m.traffic (m.feed s (xs.take (pivot xs.length))) (xs.drop (pivot xs.length))
      rw [List.length_drop] at b
      simp only [Answer.step]
      unfold pivot at *
      omega
termination_by xs.length
decreasing_by all_goals simp [pivot];omega

theorem Machine.missing (m : Machine α) (s : α) (xs : Bytes)
    (lo : 0 < xs.length) (absent : m.check s xs xs.length ≠ true) :
    (m.search s xs).index = xs.length+1 ∧ (m.search s xs).bytes = xs.length := by
  obtain ⟨_,hi,full⟩ := m.search_exact s xs
  have := mt (full _ lo (Nat.le_refl _)).mpr absent
  have := m.traffic s xs
  omega

theorem Machine.probes (m : Machine α) (s : α) (xs : Bytes) {k : Nat} (fits : xs.length < 2^k) :
    (m.search s xs).tests ≤ k := by
  induction k generalizing s xs with
  | zero =>
    have empty := List.length_eq_zero_iff.mp (by omega : xs.length = 0)
    subst xs
    rw [search]
    exact Nat.le_refl _
  | succ k ih =>
    rw [Nat.pow_succ] at fits
    rw [search]
    split
    · exact Nat.zero_le _
    dsimp only
    split
    · exact Nat.succ_le_succ (ih _ _ (by rw [List.length_take];unfold pivot;omega))
    · exact Nat.succ_le_succ (ih _ _ (by rw [List.length_drop];unfold pivot;omega))

theorem Machine.logarithmic (m : Machine α) (s : α) (xs : Bytes) :
    (m.search s xs).tests ≤ xs.length.log2 + 1 := m.probes _ _ Nat.lt_log2_self

/-- A deterministic algorithm with access only to Boolean probes. -/
inductive Tree where
  | answer (cut : Nat)
  | probe (i : Nat) (yes no : Tree)

namespace Tree

def outcomes : Tree → List Nat
  | .answer c => [c]
  | .probe _ y n => y.outcomes ++ n.outcomes

def depth : Tree → Nat
  | .answer _ => 0
  | .probe _ y n => max y.depth n.depth + 1

def follow (threshold : Nat) : Tree → Nat
  | .answer c => c
  | .probe i y n => if threshold ≤ i then y.follow threshold else n.follow threshold

theorem selected (t : Tree) (threshold : Nat) : t.follow threshold ∈ t.outcomes := by
  induction t with
  | answer => exact List.mem_singleton_self _
  | probe _ _ _ a b =>
    rw [outcomes,List.mem_append,follow]
    split
    · exact .inl a
    · exact .inr b

theorem capacity (t : Tree) : t.outcomes.length ≤ 2^t.depth := by
  induction t with
  | answer => exact Nat.le_refl _
  | probe _ l r _ _ =>
    have := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_max_left l.depth r.depth)
    have := Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_max_right l.depth r.depth)
    rw [outcomes,List.length_append,depth,Nat.pow_succ]
    omega

theorem lower {n : Nat} {t : Tree} (solves : ∀ a, 1 ≤ a → a ≤ n+1 → t.follow a = a) :
    n < 2^t.depth := by
  have subset : (List.range (n+1)).map Nat.succ ⊆ t.outcomes := by
    intro i mem
    obtain ⟨a,h,rfl⟩ := List.mem_map.mp mem
    have correct := solves (a+1) (Nat.succ_pos _)
      (Nat.succ_le_of_lt (List.mem_range.mp h))
    have hit := selected t (a+1)
    rwa [correct] at hit
  have nd : ((List.range (n+1)).map Nat.succ).Nodup := by
    rw [List.Nodup,List.pairwise_map]
    exact List.Pairwise.imp (by intro a b ne eq;exact ne (Nat.succ.inj eq)) List.nodup_range
  have bound := nd.length_le_of_subset subset
  rw [List.length_map,List.length_range] at bound
  exact Nat.lt_of_succ_le (Nat.le_trans bound t.capacity)

end Tree

theorem optimal (m : Machine α) (s : α) (xs : Bytes) (tree : Tree)
    (solves : ∀ a, 1 ≤ a → a ≤ xs.length+1 → tree.follow a = a) :
    (m.search s xs).tests ≤ tree.depth := m.probes _ _ (Tree.lower solves)

end RCompress.Cuts
