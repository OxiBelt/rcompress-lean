import RCompress.Algorithms.IndexedGreedy

namespace RCompress.LZ

/-- Test byte k first. If that agrees, verify the prefix strictly
    before k. The continuation skips the tested byte. A zero result
    means that no strict improvement over k exists. -/
def longer (a : Buffer) (i j k u : Nat) :=
  if k < u ∧ a[i+k]? = a[j+k]? then
    if compareAt a i j k = k then compareLoop a (i+k+1) (j+k+1) (k+1) (u-(k+1))
    else 0
  else 0

variable {a : Buffer} {i j k u : Nat}

theorem verified : compareAt a i j k = k ↔ Agrees a i j k := by
  rw [compare_eq]
  have := (lcp_ok a i j k).1
  constructor
  · intro eq
    exact (lcp_iff.mp (Nat.le_of_eq eq.symm)).2
  · intro yes
    exact Nat.le_antisymm this (lcp_iff.mpr ⟨Nat.le_refl _,yes⟩)

theorem joined (pre : Agrees a i j k) (point : a[i+k]? = a[j+k]?) :
    Agrees a i j (k+1) := by
  intro x lt
  by_cases eq : x = k
  · subst x;exact point
  · exact pre x (by omega)

theorem gain_iff :
    k < compareAt a i j u ↔
      (k < u ∧ a[i+k]? = a[j+k]?) ∧ compareAt a i j k = k := by
  rw [verified,compare_eq,Nat.lt_iff_add_one_le,lcp_iff]
  exact ⟨fun ⟨lt,more⟩ => ⟨⟨lt,more k (Nat.lt_succ_self _)⟩,more.prefix (by omega)⟩,
    fun ⟨⟨lt,e⟩,pre⟩ => ⟨lt,joined pre e⟩⟩

theorem longer_eq (a : Buffer) (i j k u : Nat) :
    longer a i j k u = if k < compareAt a i j u then compareAt a i j u else 0 := by
  simp only [longer,gain_iff]
  split
  next point =>
    split
    next good =>
      rw [ite_eq_left ⟨point,good⟩,Nat.add_assoc,Nat.add_assoc j k 1]
      exact continue_eq point.1 (joined (verified.mp good) point.2)
    next bad => simp [bad]
  next bad => simp [bad]

namespace Graph

def update (g : Graph) (i j : Nat) (w : Token) :=
  if j < i ∧ i-j ≤ g.limits.window then
    let n := longer g.input i j w.size (cap g.limits g.input i)
    if minimum g.limits ≤ n then Token.copy (i-j) n else w
  else w

theorem update_eq (g : Graph) (i j : Nat) (w : Token) :
    update g i j w = improve g i j w := by
  rw [improve_eq,update,bestOf,test]
  split
  next valid =>
    simp only [longer_eq,matchLength,Nat.sub_sub_self (Nat.le_of_lt valid.1)]
    split
    next larger =>
      split
      · simp [larger]
      · rfl
    next smaller =>
      have ne : ¬ minimum g.limits ≤ 0 := by unfold minimum;omega
      rw [ite_eq_right ne]
      by_cases present : minimum g.limits ≤ compareAt g.input i j (cap g.limits g.input i) <;>
        simp [present,smaller]
  next => rfl

end Graph
end RCompress.LZ
