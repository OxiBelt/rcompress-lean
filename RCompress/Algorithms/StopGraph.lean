import RCompress.Algorithms.CandidateGraph

namespace RCompress.LZ.Graph

/-- Logical prefix view. Source positions and the complete-input
    bucket lists retain their original absolute coordinates. -/
def stopAt (g : Graph) (n : Nat) : Graph :=
  {g with input := g.input.extract 0 n}

variable {g : Graph} {i n : Nat} {t : Token}

theorem size_at (le : n ≤ g.input.size) : (g.stopAt n).input.size = n := by
  simp [stopAt,le]

theorem list_at (g : Graph) (n : Nat) :
    (g.stopAt n).input.toList = g.input.toList.take n := by simp [stopAt]

theorem before_at (g : Graph) (le : i ≤ n) :
    before (g.stopAt n).input i = before g.input i := by
  rw [before,list_at,List.take_take,Nat.min_eq_left le];rfl

theorem remaining_at (g : Graph) (i n : Nat) :
    remaining (g.stopAt n).input i = (remaining g.input i).take (n-i) := by
  rw [remaining,list_at,List.drop_take];rfl

theorem edge_at (le : n ≤ g.input.size) :
    Edge g.limits (g.stopAt n).input i t ↔ Edge g.limits g.input i t ∧ i+t.size ≤ n := by
  have eq (fits : i+t.size ≤ n) :
      Edge g.limits (g.stopAt n).input i t = Edge g.limits g.input i t := by
    rw [Edge,before_at g (show i ≤ n by omega),remaining_at,List.take_take,
      Nat.min_eq_left (by omega : t.size ≤ n-i)]
    rfl
  constructor
  · intro ok
    have fit := ok.move.2
    rw [size_at le] at fit
    exact ⟨(eq fit).mp ok,fit⟩
  · rintro ⟨ok,fit⟩;exact (eq fit).mpr ok

theorem allowed_at (le : n ≤ g.input.size) :
    (g.stopAt n).Allowed i t ↔ g.Allowed i t ∧ i+t.size ≤ n := by
  change (Edge g.limits (g.stopAt n).input i t ∧ _) ↔ _
  rw [edge_at le,Allowed.eq_def]
  cases t <;> simp [stopAt,visits,and_assoc,and_comm]

end RCompress.LZ.Graph
