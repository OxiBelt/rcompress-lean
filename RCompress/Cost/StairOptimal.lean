import RCompress.Algorithms.StairLayers

namespace RCompress.Marginal

/-- The summary is the only information about the list sent
    to the query procedure. Lists no longer than cap already
    force this many distinct states. -/
theorem states (cap : Nat) (write : List Nat → Nat) (read : Nat → Nat → Nat)
    (bound : Nat)
    (space : ∀ xs, Domain xs → xs.length ≤ cap → write xs < bound)
    (answers : ∀ xs, Domain xs → xs.length ≤ cap → ∀ k ≤ cap,
      read (write xs) k = optimum xs k) :
    capacity cap ≤ bound := by
  let row (j : Fin (capacity cap)) := recover cap j.val
  have legal (j : Fin (capacity cap)) : (row j).Legal cap := (allValues j.isLt).1
  have size (j) : (row j).values.length ≤ cap := by
    rw [(row j).length (legal j)];exact (legal j).1
  let code (j : Fin (capacity cap)) := write (row j).values
  have injective (i j) (id : code i = code j) : i = j := by
    have same (k : Nat) (le : k ≤ cap) :
        optimum (row i).values k = optimum (row j).values k := by
      rw [← answers _ (row i).supported (size i) _ le,← answers _ (row j).supported (size j) _ le]
      exact congrArg (read · k) id
    have e := (sufficient (row i).supported (row j).supported cap).mpr same
    rw [(row i).realized (legal i),(row j).realized (legal j)] at e
    exact Fin.ext ((allValues i.isLt).2.symm.trans ((congrArg Layers.number e).trans
      (allValues j.isLt).2))
  exact (Numbering.numbers (capacity cap) (Stair.positive cap 6)).minimum code injective bound
    (fun i => space _ (row i).supported (size i))

def bits (cap : Nat) :=
  if capacity cap = 1 then 0 else (capacity cap - 1).log2 + 1

theorem bits_iff (cap w : Nat) : bits cap ≤ w ↔ capacity cap ≤ 2^w := by
  have nz : 0 < capacity cap := Stair.positive cap 6
  unfold bits;split
  next one => have := Nat.two_pow_pos w;omega
  next ne =>
    rw [show (capacity cap-1).log2+1 ≤ w ↔ (capacity cap-1).log2 < w by rfl,
      Nat.log2_lt (by omega)];omega

theorem maxCap {n w : Nat} (atN : capacity n ≤ 2^w) (next : 2^w < capacity (n+1))
    (k : Nat) : bits k ≤ w ↔ k ≤ n := by
  rw [bits_iff]
  constructor
  · intro h
    by_cases low : k ≤ n
    · exact low
    by_cases eq : k = n+1
    · rw [eq] at h;omega
    have le : capacity (n+1) < capacity k := Stair.strict 5 (by omega)
    omega
  · intro h
    rcases Nat.lt_or_eq_of_le h with lt|rfl
    · have le : capacity k < capacity n := Stair.strict 5 lt
      omega
    exact atN

end RCompress.Marginal
