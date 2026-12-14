import RCompress.Core.Marginal

namespace RCompress.Marginal

theorem realized (t q : Nat) (xs : List Nat) :
    (chosen t q xs).sum = dual t (chosen t q xs).length xs := by
  unfold dual
  induction xs generalizing q with
  | nil => simp [chosen,select,surplus]
  | cons x xs ih =>
    have prev := ih (step t q x)
    rw [chosen_cons]
    simp only [surplus,List.map_cons,List.sum_cons,use,decide_eq_true_eq] at prev ⊢
    split
    next => rw [List.sum_cons,List.length_cons,Nat.mul_succ];omega
    next => omega

theorem count (t q : Nat) (xs : List Nat) :
    (chosen t q xs).length = above t xs + (if t = 0 then 0 else min q (xs.count t)) := by
  induction xs generalizing q with
  | nil => simp [chosen,select,above]
  | cons x xs ih =>
    have next := ih (step t q x)
    rw [chosen_cons]
    simp only [above,List.countP_cons,List.count_cons,beq_iff_eq,step,use,decide_eq_true_eq] at *
    by_cases eq : x = t
    · subst x
      simp only [Nat.lt_irrefl,false_or,true_and,↓reduceIte] at next ⊢
      by_cases zero : t = 0
      · simp [zero] at next ⊢;omega
      by_cases used : q = 0
      · simp [used,zero] at next ⊢;omega
      have pos : 0 < t ∧ 0 < q := by omega
      simp [pos.1,pos.2,zero] at next ⊢;omega
    · simp [eq] at next ⊢
      split <;> simp_all <;> omega

def Valid (t k : Nat) (xs : List Nat) :=
  above t xs ≤ k ∧ (0 < t → k ≤ above t xs + xs.count t)

def plan (t k : Nat) (xs : List Nat) := mark t (k-above t xs) xs

theorem solved {xs : List Nat} {t k : Nat} (ok : Valid t k xs) :
    let ys := select xs (plan t k xs)
    ys.Sublist xs ∧ ys.length ≤ k ∧ (0 < t → ys.length = k) ∧
    ys.sum = dual t k xs ∧ ∀ z, Attains xs k z → z ≤ ys.sum := by
  let q := k-above t xs
  let ys := chosen t q xs
  have length : ys.length ≤ k ∧ (0 < t → ys.length = k) := by
    rw [show ys.length = _ from count t q xs]
    unfold Valid at ok
    unfold q
    split <;> omega
  have pay : ys.sum = dual t k xs := by
    rw [show ys.sum = _ from realized t q xs]
    by_cases pos : 0 < t
    · rw [length.2 pos]
    simp [dual,show t = 0 by omega]
  exact ⟨sub t q xs,length.1,length.2,pay,fun _ h => Nat.le_trans (upper h t) (Nat.le_of_eq pay.symm)⟩

end RCompress.Marginal
