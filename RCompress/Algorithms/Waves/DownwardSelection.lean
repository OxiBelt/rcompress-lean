import RCompress.Algorithms.Waves.PreorderPruning

namespace RCompress.LZ.Wave.Preference

variable {α : Type} {g : Preference α} {test : α → Bool}

/-- Membership is inherited by every weakly better witness. -/
def Down (g : Preference α) (test : α → Bool) :=
  ∀ {x y : α}, g.le x y → test y → test x

theorem Down.put (closed : Down g test) (x : α) (xs : List α) :
    (g.put x xs).filter test =
      if test x then g.put x (xs.filter test) else xs.filter test := by
  induction xs with
  | nil => by_cases yes : test x <;> simp [Preference.put,yes]
  | cons y ys ih =>
    rw [Preference.put]
    split
    next better =>
      by_cases yes : test x
      · have first := closed ((g.yes ..).mp better) yes
        rw [List.filter_cons_of_pos first,ite_eq_left yes,Preference.put,ite_eq_left better]
      · rw [ite_eq_right yes]
    next old =>
      split
      next drop =>
        by_cases member : test y
        · have yes := closed ((g.yes ..).mp drop) member
          rw [List.filter_cons_of_pos member,ite_eq_left yes,Preference.put,
            ite_eq_right old,ite_eq_left drop,ih,ite_eq_left yes]
        · rw [List.filter_cons_of_neg member,ih]
      next keep =>
        by_cases yes : test x <;> by_cases recorded : test y <;>
          simp [Preference.put,yes,recorded,ih,old,keep]

theorem Down.prune (closed : Down g test) (xs : List α) :
    (g.prune xs).filter test = g.prune (xs.filter test) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change (g.put x (g.prune xs)).filter test = _
    rw [closed.put,ih,List.filter_cons]
    split <;> rfl

theorem Down.subsequence (closed : Down g test) (xs : List α) :
    (g.prune (xs.filter test)).Sublist (g.prune xs) := by
  rw [← closed.prune]
  exact List.filter_sublist

end RCompress.LZ.Wave.Preference
