import RCompress.Cost.GuardVariable

namespace RCompress.Deflate.Screen.Residual
open LZ

variable {s t : Meter}

theorem Matches.symm (eq : Matches s t) : Matches t s := fun ts p => (eq ts p).symm

theorem forward (a : Form s) (b : Form t) (eq : Matches s t)
    (on : Variable s) (le : s.n ≤ t.n) : key s = key t := by
  obtain ⟨also,cost,phase⟩ := equalBill a b on eq
  rw [key,key,ite_eq_left on,ite_eq_left also,cost,phase]
  by_cases same : s.n = t.n
  · have qual : Bonus s ↔ Bonus t := by unfold Bonus;omega
    simp only [same,qual]
  have rejected : ¬ Bonus s := fun h => matters a b h (by omega) cost eq
  have next : ¬ Bonus t := by unfold Bonus at *;omega
  rw [ite_eq_right rejected,ite_eq_right next]

theorem last (a : Form s) (off : ¬ Variable s) (near : Stopping s) (k : Nat) :
    reply (consume s (List.replicate k (.lit 0))) 0 = true ↔ k ≤ 9-s.n := by
  rw [← represents a,key,ite_eq_right off,ite_eq_left near]
  have gap := a.gap
  unfold Stopping at near
  simp only [Key.predict,List.length_replicate,Bool.or_eq_true,Bool.and_eq_true,
    decide_eq_true_eq,beq_iff_eq]
  cases k with
  | zero => omega
  | succ k =>
    have lit : (List.replicate (k+1) (Token.lit 0)).any isLit := by rw [List.replicate_succ];rfl
    simp only [lit,or_true,and_true];omega

theorem without (a : Form s) (off : ¬ Variable s) (near : Stopping s) :
    reply (consume s (List.replicate (9-s.n) (.copy 1 3))) 0 = decide (s.sum < 10*s.n) := by
  have no : (List.replicate (9-s.n) (Token.copy 1 3)).any isLit = false := by
    simp [isLit]
  rw [← represents a,key,ite_eq_right off,ite_eq_left near]
  simp [Key.predict,no]

theorem passive (a : Form s) (b : Form t) (eq : Matches s t)
    (off : ¬ Variable s) (also : ¬ Variable t) : key s = key t := by
  have stop : Stopping s ↔ Stopping t := by
    have same := eq [] 0
    rw [independent a off,independent b also] at same
    change decide (Stopping s) = decide (Stopping t) at same
    exact (decide_eq_true_iff).symm.trans ((Bool.eq_iff_iff.mp same).trans decide_eq_true_iff)
  rw [key,key,ite_eq_right off,ite_eq_right also]
  by_cases active : Stopping s
  · have other := stop.mp active
    rw [ite_eq_left active,ite_eq_left other]
    have limit (n : Nat) : n ≤ 9-s.n ↔ n ≤ 9-t.n := by
      rw [← last a off active,← last b also other,eq]
    have same := Nat.le_antisymm ((limit _).mp (Nat.le_refl _)) ((limit _).mpr (Nat.le_refl _))
    rw [← without a off active,← without b also other,same,eq]
  · rw [ite_eq_right active,ite_eq_right (mt stop.mpr active)]

theorem exact (a : Form s) (b : Form t) : Matches s t ↔ key s = key t := by
  refine ⟨?_,sound a b⟩
  intro eq
  by_cases on : Variable s
  · rcases Nat.le_total s.n t.n with le|le
    · exact forward a b eq on le
    · exact (forward b a eq.symm (equalBill a b on eq).1 le).symm
  exact passive a b eq on (fun yes => on (equalBill b a yes eq.symm).1)

end RCompress.Deflate.Screen.Residual
