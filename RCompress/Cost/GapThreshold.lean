import RCompress.Prefix.SupportGaps

namespace RCompress.PrefixCode.PM.Gaps

/-- Threshold zero keeps the observed support. Only positive gaps
    change the retraining problem. -/
def changes (n : Nat) (gs : List Nat) :=
  (List.range' 1 n).filter (fun g => gs.contains g)
def thresholds (hist : Prices) := changes hist.length (gaps hist)

variable {xs ys gs : List Nat} {g n : Nat}

theorem membership : g ∈ changes n gs ↔ 0 < g ∧ g ≤ n ∧ g ∈ gs := by
  simp only [changes,List.mem_filter,List.mem_range',Nat.one_mul,List.contains_iff_mem]
  constructor
  · rintro ⟨⟨k,hi,rfl⟩,found⟩;exact ⟨by omega,by omega,found⟩
  · rintro ⟨lo,hi,found⟩;exact ⟨⟨g-1,by omega,by omega⟩,found⟩

theorem distinct (n : Nat) (gs : List Nat) : (changes n gs).Nodup :=
  List.Nodup.sublist List.filter_sublist (List.nodup_range' 1)

theorem triangular (n : Nat) (gs : List Nat) :
    let row := changes n gs
    row.length * (row.length+1) ≤ 2 * row.sum := by
  induction n with
  | zero => simp [changes]
  | succ n ih =>
    have size : (changes n gs).length ≤ n :=
      Nat.le_trans (List.length_filter_le ..) (Nat.le_of_eq List.length_range')
    have step : changes (n+1) gs =
        changes n gs ++ (if 1+n ∈ gs then [1+n] else []) := by
      rw [changes,changes,List.range'_1_concat,List.filter_append]
      simp [List.filter_cons]
    dsimp only at ih ⊢
    rw [step]
    split
    · rw [List.length_append,List.length_singleton,List.sum_append,List.sum_singleton,
        Nat.succ_mul,Nat.mul_succ _ (_+1)]
      omega
    · simpa using ih

theorem sum_bound (unique : xs.Nodup) (subset : xs ⊆ ys) : xs.sum ≤ ys.sum := by
  induction xs generalizing ys with
  | nil => exact Nat.zero_le _
  | cons i xs ih =>
    obtain ⟨diff,tail⟩ := List.nodup_cons.mp unique
    have found : i ∈ ys := subset (List.mem_cons_self ..)
    have rest : xs ⊆ ys.erase i := by
      intro j mem
      have neq : j ≠ i := fun eq => diff (eq ▸ mem)
      exact (List.mem_erase_of_ne neq).mpr (subset (List.mem_cons_of_mem _ mem))
    rw [(List.perm_cons_erase found).sum_nat,List.sum_cons,List.sum_cons]
    exact Nat.add_le_add_left (ih tail rest) _

theorem budget (hist : Prices) :
    (thresholds hist).length * ((thresholds hist).length+3) ≤ 2*hist.length := by
  have unique : (thresholds hist).Nodup := distinct _ _
  have subset : thresholds hist ⊆ gaps hist := fun _ m => (membership.mp m).2.2
  have := sum_bound unique subset
  have := unique.length_le_of_subset subset
  have := (dimensions hist).2
  have low : (thresholds hist).length * ((thresholds hist).length+1) ≤
      2*(thresholds hist).sum := triangular _ _
  rw [show (thresholds hist).length+3 = (thresholds hist).length+1+2 by omega,Nat.mul_add]
  omega

theorem byte_bound (cap : xs.length ≤ 256) : (thresholds xs).length ≤ 21 := by
  by_cases enough : (thresholds xs).length ≤ 21
  · exact enough
  have large := Nat.mul_le_mul (show 22 ≤ (thresholds xs).length by omega)
    (show 25 ≤ (thresholds xs).length+3 by omega)
  have := budget xs
  omega

theorem covers_threshold (hist : Prices) (n : Nat) :
    ∃ k ∈ 0::thresholds hist, mask n hist = mask k hist := by
  let allowed := (0::thresholds hist).filter (fun d => d ≤ n)
  have zero : 0 ∈ allowed := by simp [allowed]
  cases hit : allowed.max? with
  | none =>
    rw [List.max?_eq_none_iff.mp hit] at zero;contradiction
  | some k =>
    obtain ⟨mem,top⟩ := List.max?_eq_some_iff.mp hit
    obtain ⟨used,le⟩ := List.mem_filter.mp mem
    have limit := of_decide_eq_true le
    have effect (d : Nat) (found : d ∈ gaps hist) : d ≤ n ↔ d ≤ k := by
      refine ⟨fun small => top d (List.mem_filter.mpr ⟨?_,decide_eq_true small⟩),
        fun covered => Nat.le_trans covered limit⟩
      by_cases empty : d = 0
      · simp [empty]
      have first := sum_bound (xs := [d]) (ys := gaps hist) (by simp) (by simpa)
      have len := (dimensions hist).2
      rw [List.sum_singleton] at first
      exact List.mem_cons_of_mem _ (membership.mpr ⟨by omega,by omega,found⟩)
    have same (ys : List Nat) (sub : ys ⊆ gaps hist) : render n ys = render k ys := by
      induction ys with
      | nil => rfl
      | cons g gs ih =>
        have head := effect g (sub (List.mem_cons_self ..))
        rw [render,render,ih (fun _ m => sub (List.mem_cons_of_mem _ m))]
        simp only [head]
    exact ⟨k,used,by simp only [mask,same _ (List.Subset.refl _)]⟩

def peaks := render 0 (List.range' 1 21) ++ [0,0,0,0]

theorem attainable : peaks.length = 256 ∧ (thresholds peaks).length = 21 := by decide +kernel

end RCompress.PrefixCode.PM.Gaps
