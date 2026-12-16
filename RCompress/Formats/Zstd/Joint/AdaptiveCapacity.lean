import RCompress.Formats.Zstd.Joint.ParallelAddress

namespace RCompress.Zstd.Joined.Stored.Compact.Layout.Adaptive

def flags (ps : List Nat) (g : Nat) := ps.map fun k => decide (k ≤ g)

def score (ps : List Nat) (g : Nat) := ps.countP fun k => decide (k ≤ g)

theorem monotone {g h : Nat} (le : g ≤ h) (ps : List Nat) : score ps g ≤ score ps h := by
  induction ps with
  | nil => exact Nat.le_refl _
  | cons k ps ih =>
    simp only [score,List.countP_cons,decide_eq_true_eq] at ih ⊢
    split <;> split <;> omega

theorem strict {g k : Nat} {ps : List Nat} (lt : g < k) (hit : k ∈ ps) :
    score ps g < score ps k := by
  induction ps with
  | nil => contradiction
  | cons p ps ih =>
    have le := monotone (Nat.le_of_lt lt) ps
    rcases List.mem_cons.mp hit with eq|mem
    · subst p
      simp only [score,List.countP_cons,decide_eq_true_eq] at le ⊢
      split <;> split <;> omega
    · have gap := ih mem
      simp only [score,List.countP_cons,decide_eq_true_eq] at gap ⊢
      split <;> split <;> omega

def expand (ps : List Nat) (c : Nat) := ps.map fun k => decide (score ps k ≤ c)

theorem sufficient (ps : List Nat) (g : Nat) : expand ps (score ps g) = flags ps g := by
  apply List.map_congr_left
  intro k mem
  rcases Nat.lt_or_ge g k with lt|ge
  · simp [Nat.not_le.mpr (strict lt mem),Nat.not_le.mpr lt]
  · simp [monotone ge,ge]

/-- Full masks can choose arbitrary new probes, including unsorted
    and repeated indices. Leaves are the announced group. -/
inductive Tree where
  | done (answer : Nat)
  | ask (keys : List Nat) (next : List Bool → Tree)

namespace Tree

def run (g : Nat) : Tree → Nat
  | .done x => x
  | .ask ps next => run g (next (flags ps g))

def leaves : Tree → List Nat
  | .done x => [x]
  | .ask ps next =>
    (List.range (ps.length+1)).flatMap fun c => leaves (next (expand ps c))

theorem reached (t : Tree) (g : Nat) : run g t ∈ t.leaves := by
  induction t with
  | done => exact List.mem_cons_self
  | ask ps next ih =>
    rw [run,leaves,List.mem_flatMap]
    have low : score ps g ≤ ps.length := List.countP_le_length
    exact ⟨score ps g,List.mem_range.mpr (by omega),by rw [sufficient];exact ih _⟩

def Correct (t : Tree) (n : Nat) := ∀ g < n, run g t = g

theorem distinguish {t : Tree} {n : Nat} (ok : t.Correct n) : n ≤ t.leaves.length := by
  have included : List.range n ⊆ t.leaves := by
    intro g hit
    exact ok g (List.mem_range.mp hit) ▸ reached t g
  simpa using List.nodup_range.length_le_of_subset included

end Tree
end RCompress.Zstd.Joined.Stored.Compact.Layout.Adaptive
