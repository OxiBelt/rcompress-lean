import RCompress.Prefix.LengthOptimum

namespace RCompress.PrefixCode.PM

variable {n b k : Nat} {xs ls : List Nat}

theorem area_size (b : Nat) (ls : List Nat) : ls.length ≤ area b ls := by
  induction ls with
  | nil => exact Nat.le_refl _
  | cons k ks ih =>
    rw [area_cons,List.length_cons]
    have := Nat.two_pow_pos (b-k)
    omega

theorem member_size (b : Nat) (m : k ∈ ls) :
    2^(b-k) + ls.length ≤ area b ls + 1 := by
  induction ls with
  | nil => contradiction
  | cons a tail ih =>
    rw [List.length_cons,area_cons]
    rcases List.mem_cons.mp m with rfl | later
    · have := area_size b tail;omega
    · have := ih later;have := Nat.two_pow_pos (b-a);omega

theorem Kraft.positive (ok : Kraft n b ls) (many : 2 ≤ n) (m : k ∈ ls) :
    0 < k := by
  have le := member_size b m
  have := ok.size
  have := ok.space
  by_cases zero : k = 0
  · rw [zero,Nat.sub_zero] at le
    omega
  · omega

theorem area_divisible (b : Nat) (longest : ∀ l ∈ ls, l ≤ k) :
    2^(b-k) ∣ area b ls := by
  induction ls with
  | nil => exact Nat.dvd_zero _
  | cons v vs ih =>
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp longest
    rw [area_cons]
    exact Nat.dvd_add (Nat.pow_dvd_pow 2 (by omega)) (ih tail)

theorem shorten (pos : ∀ x ∈ xs, 0 < x) (same : ls.length = xs.length)
    (mem : k ∈ ls) (range : 0 < k ∧ k ≤ b) (fit : ∀ l ∈ ls, l ≤ b) :
    ∃ ys, ys.length = ls.length ∧ (∀ j ∈ ys, j ≤ b) ∧
      area b ys = area b ls + 2^(b-k) ∧ pathCost xs ys < pathCost xs ls := by
  induction xs generalizing ls with
  | nil =>
    have : ls = [] := List.length_eq_zero_iff.mp same
    subst ls;contradiction
  | cons x xs ih =>
    cases ls with
    | nil => contradiction
    | cons a tail =>
      obtain ⟨positive,rest⟩ := List.forall_mem_cons.mp pos
      obtain ⟨head,valid⟩ := List.forall_mem_cons.mp fit
      rcases List.mem_cons.mp mem with rfl | later
      · refine ⟨(k-1)::tail,rfl,List.forall_mem_cons.mpr ⟨by omega,valid⟩,?_,?_⟩
        · rw [area_cons,area_cons,show b-(k-1) = b-k+1 by omega,Nat.pow_succ]
          omega
        · rw [path_cons,path_cons]
          exact Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left (by omega) positive) _
      · obtain ⟨ys,len,h,eq,cheap⟩ := ih rest (Nat.succ.inj same) later valid
        refine ⟨a::ys,by simp [len],List.forall_mem_cons.mpr ⟨head,h⟩,?_,?_⟩
        · rw [area_cons,area_cons,eq,Nat.add_assoc]
        · rw [path_cons,path_cons]
          exact Nat.add_lt_add_left cheap _

/-- Nonzero prices forbid a spare slot at the deepest active level. -/
theorem saturation (ok : Kraft xs.length b ls) (many : 2 ≤ xs.length)
    (positive : ∀ x ∈ xs, 0 < x)
    (best : ∀ ys, Kraft xs.length b ys → pathCost xs ls ≤ pathCost xs ys) :
    area b ls = 2^b := by
  apply Nat.le_antisymm ok.space
  apply Nat.le_of_not_gt
  intro slack
  cases h : ls.max? with
  | none =>
    have size := ok.size
    rw [List.max?_eq_none_iff.mp h,List.length_nil] at size
    omega
  | some k =>
    obtain ⟨mem,bound⟩ := List.max?_eq_some_iff.mp h
    have divides := Nat.dvd_sub (Nat.pow_dvd_pow 2 (show b-k ≤ b by omega))
      (area_divisible b bound)
    have space := Nat.le_of_dvd (show 0 < 2^b - area b ls by omega) divides
    obtain ⟨ys,size,valid,eq,cheaper⟩ := shorten positive ok.size mem
      ⟨ok.positive many mem,ok.depth k mem⟩ ok.depth
    exact Nat.not_le_of_gt cheaper (best ys ⟨size.trans ok.size,valid,by omega⟩)

theorem full (sorted : Sorted xs) (depth : 0 < b) (many : 2 ≤ xs.length)
    (room : xs.length ≤ 2^b) (positive : ∀ x ∈ xs, 0 < x) :
    area b (encode xs b) = 2^b :=
  saturation (encode_ok sorted depth room) many positive (fun _ => minimum sorted depth)

end RCompress.PrefixCode.PM
