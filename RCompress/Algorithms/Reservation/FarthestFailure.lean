import RCompress.Algorithms.Reservation.LargestStep

namespace RCompress.LZ.Reservation

/-- Two grant levels. Additional setup work is unavailable after the
    second demanded byte, even though individual caps never shrink. -/
def plateau : Budget where
  cap n := if n ≤ 1 then ⟨2,2,2⟩ else ⟨3,4,4⟩
  monotone := by
    intro i j le
    split <;> split <;> simp only [Bill.within] <;> omega

theorem falseRefusal :
    greedy plateau 3 = none ∧ oracle plateau 3 = some [3,1] := by
  decide +kernel

theorem waste :
    let p := ratio 3 4 5 2 (by decide)
    greedy p 4 = some [4,3,1] ∧ oracle p 4 = some [4,2,1] := by
  decide +kernel

theorem smallest (p : Budget) (n : Nat) (small : n ≤ 2) :
    greedy p n = oracle p n := by
  rcases n with _|_|_|n
  · exact (correct.mpr (origin p)).symm
  · by_cases enough : 1 ≤ reach p 0 0
    · have ok := more (start p) (affordable.mpr ⟨Nat.zero_lt_succ 0,enough⟩)
      have best : Best p 1 [1] := ⟨ok,fun _ v => v.1.cost⟩
      rw [correct.mpr best]
      simp [greedy,farthest,top,Nat.min_eq_left enough]
    · have no : ¬∃ xs, Valid p 1 xs := by
        rintro ⟨xs,valid⟩
        have shape := allSteps.mpr valid.1
        change xs ∈ [[1]] at shape
        rw [List.mem_singleton] at shape
        subst xs
        exact enough (affordable.mp (prior valid).2).2
      rw [noneIff.mpr no]
      have zero : reach p 0 0 = 0 := by omega
      simp [greedy,farthest,top,zero]
  · by_cases big : 2 ≤ reach p 0 0
    · have ok := more (start p) (affordable.mpr ⟨Nat.zero_lt_succ 1,big⟩)
      have best : Best p 2 [2] := ⟨ok,fun _ v => v.1.cost⟩
      rw [correct.mpr best]
      simp [greedy,farthest,top,Nat.min_eq_left big]
    · have alternatives (xs : List Nat) (valid : Valid p 2 xs) :
          xs = [2,1] ∧ 1 ≤ reach p 0 0 ∧ 2 ≤ reach p 1 1 := by
        have shape := allSteps.mpr valid.1
        change xs ∈ [[2],[2,1]] at shape
        rcases List.mem_cons.mp shape with rfl|rest
        · exact False.elim (big (affordable.mp (prior valid).2).2)
        · rw [List.mem_singleton] at rest
          subst xs
          have e := prior valid
          exact ⟨rfl,(affordable.mp (prior e.1).2).2,(affordable.mp e.2).2⟩
      by_cases possible : ∃ xs, Valid p 2 xs
      · obtain ⟨xs,hit,best⟩ := attained possible
        obtain ⟨rfl,one,two⟩ := alternatives xs best.1
        rw [hit]
        have eq : reach p 0 0 = 1 := by omega
        simp [greedy,farthest,top,eq,Nat.min_eq_left two]
      · rw [noneIff.mpr possible]
        cases eq : greedy p 2 with
        | none => rfl
        | some ys => exact False.elim (possible ⟨_,greedyValid eq⟩)
  · omega

end RCompress.LZ.Reservation
