import RCompress.Cost.CutTest

namespace RCompress.Brotli.Common.Test

def merge (x y : Test) : Test :=
  let cap := min x.cap y.cap
  ⟨cap,x.interior.intersect y.interior,(x.atCut cap).intersect (y.atCut cap)⟩

theorem entry (x y : Test) (c : Nat) (le : c ≤ (x.merge y).cap) :
    (x.merge y).atCut c = (x.atCut c).intersect (y.atCut c) := by
  rw [atCut]
  split
  next eq => rw [eq]; rfl
  next different =>
    have lt := Nat.lt_of_le_of_ne le different
    change c < min x.cap y.cap at lt
    rw [atCut,atCut,ite_eq_right (by omega : ¬ c = x.cap),ite_eq_right (by omega : ¬ c = y.cap)]
    rfl

theorem admit_merge (x y : Test) (c : Nat) :
    (x.merge y).admit c = true ↔ x.admit c = true ∧ y.admit c = true := by
  by_cases zero : c = 0
  · subst c; simp [admit]
  have small := Nat.pos_of_ne_zero zero
  rw [positive _ small,positive _ small,positive _ small]
  by_cases le : c ≤ (x.merge y).cap
  · rw [entry x y c le,Anchor.intersection small]
    simp only [merge,Nat.le_min] at le ⊢
    grind
  · simp only [merge,Nat.le_min] at le ⊢
    grind

theorem comm (x y : Test) : x.merge y = y.merge x := by
  simp only [merge,Nat.min_comm,Anchor.comm]

theorem assoc (x y z : Test) : (x.merge y).merge z = x.merge (y.merge z) := by
  have a : min (x.merge y).cap z.cap ≤ (x.merge y).cap := Nat.min_le_left ..
  have b : min x.cap (y.merge z).cap ≤ (y.merge z).cap := Nat.min_le_right ..
  have left := entry x y _ a
  have right := entry y z _ b
  rw [merge.eq_def (x.merge y) z,merge.eq_def x (y.merge z)]
  dsimp only
  rw [left,right]
  simp only [merge,Nat.min_assoc,Anchor.assoc]

theorem idem (x : Test) : merge x x = x := by
  simp [merge,atCut,Anchor.idem]

end RCompress.Brotli.Common.Test
