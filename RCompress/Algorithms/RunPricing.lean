import RCompress.Algorithms.RunCorners

namespace RCompress.Brotli.Run

/-- An absent symbol differs from a singleton with zero bit cost.
    The repeat price includes the extra bits of one digit. -/
structure Rates where
  direct : Option Nat
  chain : Option Nat
  deriving Repr, BEq

def Rates.allows (p : Rates) (l k : Nat) : Bool :=
  (p.direct.isSome || l == 0) && (p.chain.isSome || k == 0)

def Rates.pay (p : Rates) (l k : Nat) := p.direct.getD 0*l + p.chain.getD 0*k

def candidates (r n m : Nat) (p : Rates) :=
  (options r n m).filter (fun i => p.allows (literals r n m i) i)

def best (r n m : Nat) (p : Rates) :=
  (candidates r n m p).minOn? (fun k => p.pay (literals r n m k) k)

variable {r n m i j k l : Nat} {p : Rates}

theorem early : literals r n m 0 = n := by simp [literals,repeats,capacity]

theorem legal (hr : 2 ≤ r) (le : m ≤ n) (pick : best r n m p = some i) :
    i ≤ levels r (n-m) ∧ m ≤ literals r n m i ∧
    Mix r n (literals r n m i) i ∧ p.allows (literals r n m i) i = true := by
  have seen : i ∈ candidates r n m p := by
    rw [best] at pick
    by_cases empty : candidates r n m p = []
    · simp [empty] at pick
    rw [List.minOn?_eq_some_minOn empty] at pick
    cases pick;exact List.minOn_mem
  obtain ⟨part,enabled⟩ := List.mem_filter.mp seen
  have cap : i ≤ levels r (n-m) := by simp [options] at part;omega
  have chosen := valid hr le cap
  exact ⟨cap,chosen.1,chosen.2,enabled⟩

theorem coversOn (hr : 2 ≤ r) (cap : i ≤ levels r (n-m))
    (enabled : p.allows (literals r n m i) i) :
    ∃ j ∈ candidates r n m p, p.pay (literals r n m j) j ≤ p.pay (literals r n m i) i := by
  by_cases left : p.direct.isSome
  · by_cases right : p.chain.isSome
    · obtain ⟨j,mem,cheap⟩ := corners hr (p.direct.getD 0) (p.chain.getD 0) cap
      exact ⟨j,List.mem_filter.mpr ⟨mem,by simp [Rates.allows,left,right]⟩,cheap⟩
    · have zero : i = 0 := by simpa [Rates.allows,left,right] using enabled
      exact ⟨i,List.mem_filter.mpr ⟨by simp [options,zero],enabled⟩,Nat.le_refl _⟩
  · have zero : literals r n m i = 0 := by
      simp [Rates.allows,left] at enabled;exact enabled.1
    have last : i = levels r (n-m) := by
      by_cases short : i < levels r (n-m)
      · have := staircase hr short (Nat.le_refl _);omega
      · omega
    exact ⟨i,List.mem_filter.mpr ⟨by simp [options,last],enabled⟩,Nat.le_refl _⟩

/-- The search also covers arbitrary segmentations and relaxations in
    which independent repeat chains may be adjacent. -/
theorem optimum (hr : 2 ≤ r) (mix : Mix r n l k) (low : m ≤ l) (avail : p.allows l k) :
    ∃ j, best r n m p = some j ∧ p.pay (literals r n m j) j ≤ p.pay l k := by
  obtain ⟨i,bound,digits,count⟩ := covers hr mix low
  have yes : p.allows (literals r n m i) i := by
    simp only [Rates.allows,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at avail ⊢
    exact ⟨avail.1.imp_right (by omega),avail.2.imp_right (by omega)⟩
  obtain ⟨v,mem,cheap⟩ := coversOn hr bound yes
  exact ⟨_,List.minOn?_eq_some_minOn (List.ne_nil_of_mem mem),
    Nat.le_trans (List.apply_minOn_le_of_mem (f := fun k => p.pay (literals r n m k) k) mem) (Nat.le_trans cheap
      (Nat.add_le_add (Nat.mul_le_mul_left _ count) (Nat.mul_le_mul_left _ digits)))⟩

theorem work (r n m : Nat) (p : Rates) : (candidates r n m p).length ≤ 3 :=
  List.length_filter_le ..

theorem radix_bounds (n m : Nat) (cap : n ≤ 1128) :
    levels 4 (n-m) ≤ 5 ∧ levels 8 (n-m) ≤ 4 := by
  by_cases large : 3 ≤ n-m
  · rw [level_iff (by decide : 2 ≤ 4) large,level_iff (by decide : 2 ≤ 8) large]
    have := show capacity 4 5 = 1366 ∧ capacity 8 4 = 4682 by decide
    omega
  · simp [levels,show n-m < 3 by omega]

end RCompress.Brotli.Run
