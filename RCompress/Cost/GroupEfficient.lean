import RCompress.Cost.InitialPeak

namespace RCompress.Brotli.Common

variable {d c : Nat} {xs : List Client}

theorem baseline_spec (ok : Valid d xs) :
    Supports d (baseline d xs) xs ∧
      price xs .sequential (baseline d xs) ≤ price xs .sequential 0 ∧
      ∀ z, Supports d z xs → price xs .sequential z ≤ price xs .sequential 0 →
        z ≤ baseline d xs := by
  let k := freeCut d (price xs .sequential 0) xs
  have le : k ≤ d := cut_bound ..
  have valid : Valid d (xs++[probe d k]) := by
    rw [Valid,List.forall_mem_append,List.forall_mem_singleton]
    exact ⟨ok,probe_valid ..⟩
  have rule (z : Nat) :
      Supports d z (xs++[probe d k]) ↔ Supports d z xs ∧ z ≤ k := by
    simp only [Supports,List.forall_mem_append,List.forall_mem_singleton,probe_test le,and_assoc]
  obtain ⟨h,high⟩ := optimal valid
  obtain ⟨yes,low⟩ := (rule _).mp h
  exact ⟨yes,(zero_price ok yes).mpr low,fun z a b =>
    high z ((rule z).mpr ⟨a,(zero_price ok a).mp b⟩)⟩

theorem sequential_iff (ok : Valid d xs) :
    Efficient d xs .sequential c ↔ Supports d c xs ∧ baseline d xs ≤ c := by
  rw [efficient_iff ok]
  obtain ⟨yes,low,maximal⟩ := baseline_spec ok
  refine and_congr_right fun head => ?_
  have monotone : price xs .sequential 0 ≤ price xs .sequential c := by
    by_cases z : c = 0
    · subst c;exact Nat.le_refl _
    · exact (curve ok (empty_cut ok) head (Nat.pos_of_ne_zero z) _).1
  constructor
  · intro high
    by_cases gt : c < baseline d xs
    · have := high _ yes gt;omega
    · omega
  · intro minCut z available lt
    obtain ⟨le,plateau,_⟩ := curve ok head available lt .sequential
    by_cases eq : price xs .sequential c = price xs .sequential z
    · have := maximal z available (Nat.le_of_eq (plateau eq).symm)
      omega
    · omega

theorem noWords_constant (none : ∀ x ∈ xs, x.noWords) (m : Use) (c z : Nat) :
    price xs m c = price xs m z := by
  have eq : select xs c = select xs z := by
    apply List.map_congr_left
    intro x hit
    simp [Client.choose,none x hit]
  rw [price,price,eq]

theorem concurrent_iff (ok : Valid d xs) :
    Efficient d xs .concurrent c ↔
      Supports d c xs ∧ ((reduce d xs).interior = .free → c = optimalCut d xs) := by
  rw [efficient_iff ok,free]
  obtain ⟨yes,maximal⟩ := optimal ok
  refine and_congr_right fun head => ?_
  constructor
  · intro strict none
    have le := maximal c head
    by_cases gt : c < optimalCut d xs
    · have := strict _ yes gt
      rw [noWords_constant none _ c (optimalCut d xs)] at this
      omega
    · omega
  · intro final z available lt
    obtain ⟨le,_,words⟩ := curve ok head available lt .concurrent
    by_cases eq : price xs .concurrent c = price xs .concurrent z
    · have := final (words rfl eq)
      have := maximal z available
      omega
    · omega

end RCompress.Brotli.Common
