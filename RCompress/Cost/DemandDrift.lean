import RCompress.Cost.DemandChain

namespace RCompress.LZ.Demand.Chain

variable {b l m j k cap : Nat} {g : Nat → Prop}

/-- In token j the final min(l,m-j) positions will be required. -/
def tail (b l m i : Nat) :=
  i ≤ b ∨ ∃ j k, 0 < k ∧ k ≤ l ∧ j < m ∧ l+j < k+m ∧ i = b+j*l+k

theorem tail_iff (lo : 0 < k) (hi : k ≤ l) (lt : j < m) :
    tail b l m (b+j*l+k) ↔ l+j < k+m := by
  constructor
  · rintro (small|⟨_,_,x,y,_,bound,e⟩)
    · omega
    · obtain ⟨rfl,rfl⟩ := unique lo hi x y e
      exact bound
  · exact fun h => .inr ⟨j,k,lo,hi,lt,h,rfl⟩

theorem edge (positive : 0 < l) (le : j ≤ m) : tail b l m (b+j*l) := by
  cases j with
  | zero => left;omega
  | succ j =>
    rw [Nat.succ_mul,← Nat.add_assoc]
    exact (tail_iff positive (Nat.le_refl _) (by omega)).mpr (by omega)

theorem prior (positive : 0 < l) (le : j < m) (fit : l+1 ≤ b) (hi : k ≤ l)
    (needed : k = 0 ∨ l+j < k+m) : tail b l m (b+j*l-(l+1)+k) := by
  cases j with
  | zero => simp only [Nat.zero_mul];left;omega
  | succ j =>
    rw [Nat.succ_mul]
    cases k with
    | zero =>
      cases j with
      | zero => left;omega
      | succ t =>
        rw [Nat.succ_mul]
        rw [show b+(t*l+l+l)-(l+1)+0 = b+t*l+(l-1) by omega]
        by_cases small : l = 1
        · rw [show l-1 = 0 by omega,Nat.add_zero];exact edge positive (by omega)
        · exact (tail_iff (by omega) (by omega) (by omega)).mpr (by omega)
    | succ k =>
      rw [show b+(j*l+l)-(l+1)+(k+1) = b+j*l+k by omega]
      by_cases zero : k = 0
      · rw [zero,Nat.add_zero];exact edge positive (by omega)
      · exact (tail_iff (by omega) (by omega) (by omega)).mpr (by omega)

theorem closedTail (positive : 0 < l) (fit : l+1 ≤ b) :
    Closed cap (tail b l m) b (copies (l+1) l m) := by
  apply relation.mpr
  intro j lt k lo hi paid i src
  have use := (tail_iff lo hi lt).mp paid
  have orig := Query.sub _ _ src
  simp only [Query.sources,List.mem_cons,List.not_mem_nil,or_false,
    Nat.mod_eq_of_lt (by omega : k < l+1)] at orig
  rcases orig with rfl|rfl|rfl
  · exact prior positive lt fit (k := 0) (by omega) (.inl rfl)
  · exact edge positive (by omega)
  · exact prior positive lt fit hi (.inr use)

theorem forced {j k : Nat} (ok : Closed cap g b (copies (l+1) l m)) (small : cap < l+1)
    (fit : l+1 ≤ b) (final : g (b+m*l)) (lo : 0 < k) (hi : k ≤ l)
    (lt : j < m) (use : l+j < k+m) : g (b+j*l+k) := by
  by_cases last : k = l
  · rw [last,Nat.add_assoc,← Nat.succ_mul]
    exact endpoints ok (by omega) final _ (by omega)
  · have later := forced ok small fit final (by omega : 0 < k+1)
      (by omega) (by omega : j+1 < m) (by omega)
    have src := relation.mp ok (j+1) (by omega) (k+1) (by omega) (by omega) later
    apply src
    simp only [Query.needs,Nat.mod_eq_of_lt (by omega : k+1 < l+1)]
    rw [ite_eq_right (by omega : ¬(k+1=0 ∨ l+1 ≤ cap)),Nat.succ_mul]
    simp;omega
termination_by l-k
decreasing_by omega

end RCompress.LZ.Demand.Chain
