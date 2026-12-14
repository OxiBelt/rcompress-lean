import RCompress.Algorithms.PassCount

namespace RCompress.Deflate.Screen.Residual
open LZ

variable {s t : Meter}

theorem midCount (band : Band s) :
    1 ≤ weight s ∧ weight s ≤ 7 ∧ s.sum + weight s = 88 := by
  unfold Band at band;unfold weight Stopping;split <;> omega

theorem midBand (low : 1 ≤ weight s) (high : weight s ≤ 7) : Band s := by
  unfold weight Stopping at low high
  unfold Band
  split at low <;> split at high <;> omega

theorem adjust (a : Form s) (b : Form t) (eq : CountEq s t) (on : Variable s) :
    Variable t ∧ s.sum = t.sum := by
  obtain ⟨ts,band⟩ := reaches a on
  obtain ⟨lo,hi,price⟩ := midCount band
  rw [eq] at lo hi price
  have other := midBand lo hi
  have amount := (midCount other).2.2
  have rate := (indicator ts).1
  unfold Band at other
  rw [joined b.small] at other
  simp only at other
  rw [joined a.small,joined b.small] at price
  rw [joined b.small] at amount
  simp only at price amount
  unfold Variable;omega

theorem difference (a : Form s) (b : Form t)
    (on : Bonus s) (later : s.n < t.n) (cost : s.sum = t.sum) : ¬ CountEq s t := by
  obtain ⟨ts,len,lo,hi⟩ := elevated a on
  intro eq
  have h := eq ts
  rw [joined a.small,joined b.small] at h
  simp only [weight,Stopping] at h
  split at h <;> split at h <;> omega

theorem CountEq.symm (h : CountEq s t) : CountEq t s := fun xs => (h xs).symm

theorem before (a : Form s) (b : Form t) (eq : CountEq s t) (on : Variable s) (le : s.n ≤ t.n) :
    classOf s = classOf t := by
  obtain ⟨also,cost⟩ := adjust a b eq on
  simp only [classOf,key,on,also,↓reduceIte,cost]
  by_cases same : s.n = t.n
  · have both : Bonus s ↔ Bonus t := by unfold Bonus;omega
    simp only [same,both];split <;> rfl
  have miss : ¬ Bonus s := fun h => difference a b h (by omega) cost eq
  have next : ¬ Bonus t := by unfold Bonus at *;omega
  rw [ite_eq_right miss,ite_eq_right next];rfl

theorem passiveWeight (a : Form s) (off : ¬Variable s) (ts : List Token) (pos : Nat) :
    reply (consume s ts) pos = decide (weight (consume s ts) = 8) := by
  rw [independent a off,joined a.small]
  have h := indicator ts
  unfold Variable at off
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  unfold weight Stopping
  dsimp only
  split <;> omega

theorem necessary (a : Form s) (b : Form t) : CountEq s t ↔ classOf s = classOf t := by
  refine ⟨?_,countOK a b⟩
  intro eq
  by_cases on : Variable s
  · rcases Nat.le_total s.n t.n with le|le
    · exact before a b eq on le
    · exact (before b a eq.symm (adjust a b eq on).1 le).symm
  have off : ¬ Variable t := fun h => on (adjust b a eq.symm h).1
  have same : Matches s t := by
    intro ts p
    rw [passiveWeight a on,passiveWeight b off,eq]
  exact congrArg Key.erase ((exact a b).mp same)

end RCompress.Deflate.Screen.Residual
