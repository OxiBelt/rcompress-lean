import RCompress.Experiments.TradeFile

namespace RCompress.Shared.Sharp
open Wire Brotli Resize Retention

variable {n j k : Nat} {b : Bool}

theorem domain (lo : 10 ≤ n) :
    Preserves (size 10) (size n-size 10) (size j) k [point n] ↔
      k ≤ size n-size 10 ∧ min (size j) (size n)+k = size n := by
  have order : size 10 ≤ size n := (Retention.compare lo).mpr lo
  simp only [Preserves,List.forall_mem_singleton,address,point,distance,Nat.min_eq_left order]
  repeat' split
  all_goals simp <;> omega

theorem all_points (lo : 10 ≤ n) (hi : n ≤ limit b) :
    (j,k) ∈ choices [point n] 10 (size n-size 10) (limit b) ↔
      10 ≤ j ∧ j ≤ n ∧ k = size n-size j := by
  rw [correct (by decide),Efficient]
  simp only [Legal,domain lo]
  constructor
  · rintro ⟨⟨low,_,cap,eq⟩,optimal⟩
    by_cases le : j ≤ n
    · have := (Retention.compare lo).mpr le
      exact ⟨low,le,by omega⟩
    · have newer : size n ≤ size j := (Retention.compare low).mpr (by omega)
      have same := optimal n 0 ⟨lo,hi,Nat.zero_le _,by simp⟩ newer (Nat.zero_le _)
      omega
  · rintro ⟨low,le,rfl⟩
    have a := (Retention.compare lo).mpr le
    have c : size 10 ≤ size j := (Retention.compare low).mpr low
    refine ⟨⟨low,by omega,by omega,by omega⟩,?_⟩
    rintro u v ⟨ok,_,cap,eq⟩ old shorter
    have same : size j = size u := by omega
    have less := (Retention.compare low).mp old
    have more := (Retention.compare ok).mp (Nat.le_of_eq same)
    exact ⟨by omega,by omega⟩

/-- Each sharp claim is about finite files in the model. No large
    dictionary or source file needs to be allocated to check the proof. -/
theorem sharp (s : Standard) (b : Bool) :
    ∃ q, Selection.plan s b (size (limit b)+4) (file (limit b)).put
        (wire b (limit b)) = some q ∧
      q.menu.length = (if b then 53 else 15) ∧
      ∀ j k, (j,k) ∈ q.menu ↔ 10 ≤ j ∧ j ≤ limit b ∧ k = size (limit b)-size j := by
  have lo : 10 ≤ limit b := by cases b <;> decide
  obtain ⟨q,read,menu⟩ := witness s lo (Nat.le_refl (limit b))
  refine ⟨q,read,?_,?_⟩
  · rw [menu]
    cases b <;> decide +kernel
  · intro j k
    rw [menu]
    exact all_points lo (Nat.le_refl _)

end RCompress.Shared.Sharp
