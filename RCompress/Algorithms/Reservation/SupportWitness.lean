import RCompress.Algorithms.Reservation.SupportingWeights

namespace RCompress.LZ.Reservation

namespace Regret

namespace Levels

namespace Trade

namespace Bits

def endpoints (q : Point) (rows : List Point) : List Weights :=
  (1,0)::(rows.filter (fun z => decide (z.writes < q.writes))).map (turn q)

variable {a b : Weights} {q z : Point} {rows : List Point}

theorem opposing (live : 0 < b.1+b.2) (preferred : prefers b q z)
    (less : z.writes < q.writes) : q.excess ≤ z.excess := by
  apply Nat.le_of_not_gt
  intro lower
  unfold prefers weight at preferred
  rcases Nat.eq_zero_or_pos b.1 with zero|pos
  · have gt := Nat.mul_lt_mul_of_pos_left lower (by omega : 0 < b.2)
    rw [zero,Nat.zero_mul,Nat.zero_mul] at preferred
    omega
  · have gt := Nat.mul_lt_mul_of_pos_left less pos
    have le := Nat.mul_le_mul_left b.2 (Nat.le_of_lt lower)
    omega

theorem maximumLower (live : 0 < b.1+b.2) (supports : ∀ z ∈ rows, prefers b q z) :
    ∃ a ∈ endpoints q rows, 0 < a.1+a.2 ∧ prior a b ∧
      ∀ z ∈ rows, z.writes < q.writes → prior (turn q z) a := by
  induction rows with
  | nil =>
    refine ⟨(1,0),by simp [endpoints],by decide,?_,by simp⟩
    simp [prior]
  | cons x xs ih =>
    obtain ⟨a,mem,pos,le,front⟩ := ih (fun z yes => supports z (by simp [yes]))
    have inside : a ∈ endpoints q (x::xs) := by
      simp only [endpoints,List.mem_cons,List.mem_map,List.mem_filter,decide_eq_true_eq] at mem ⊢
      grind
    by_cases limit : x.writes < q.writes
    · have price := supports x (List.mem_cons_self ..)
      have low := (left b (Nat.le_of_lt limit) (opposing live price limit)).mp price
      by_cases enough : prior (turn q x) a
      · refine ⟨a,inside,pos,le,?_⟩
        intro z h strict
        rcases List.mem_cons.mp h with rfl|t
        · exact enough
        · exact front z t strict
      · have reverse : prior a (turn q x) := by unfold prior at *;omega
        refine ⟨turn q x,?_,?_,low,?_⟩
        · simp only [endpoints,List.mem_cons,List.mem_map,List.mem_filter,decide_eq_true_eq]
          exact Or.inr ⟨x,⟨Or.inl rfl,limit⟩,rfl⟩
        · dsimp only [turn];omega
        · intro z h strict
          rcases List.mem_cons.mp h with rfl|t
          · exact Nat.le_refl _
          · exact ordered (front z t strict) reverse pos
    · refine ⟨a,inside,pos,le,?_⟩
      intro z h strict
      rcases List.mem_cons.mp h with rfl|t
      · contradiction
      · exact front z t strict

end Bits

end Trade

end Levels

end Regret

end RCompress.LZ.Reservation
