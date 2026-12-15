import RCompress.Formats.Deflate.JointPruning

namespace RCompress.LZ.Wave.Preference

variable {α : Type} (g : Preference α) (test : α → Bool)

theorem filter_put (constant : ∀ x y, g.le x y → test x = test y)
    (x : α) (xs : List α) :
    (g.put x xs).filter test =
      if test x then g.put x (xs.filter test) else xs.filter test := by
  induction xs with
  | nil => by_cases yes : test x <;> simp [put,yes]
  | cons y ys ih =>
    rw [put]
    split
    next kept =>
      have same := constant y x ((g.yes ..).mp kept)
      by_cases yes : test x
      · rw [List.filter_cons,same,ite_eq_left yes,ite_eq_left yes,put,ite_eq_left kept]
      · rw [ite_eq_right yes]
    next no =>
      split
      next drop =>
        have same := constant x y ((g.yes ..).mp drop)
        rw [ih,List.filter_cons,← same]
        by_cases yes : test x <;> simp [yes,put,no,drop]
      next apart =>
        rw [List.filter_cons,List.filter_cons,ih]
        by_cases left : test x <;> by_cases right : test y <;>
          simp [left,right,put,no,apart]

theorem filter_prune (constant : ∀ x y, g.le x y → test x = test y) (xs : List α) :
    (g.prune xs).filter test = g.prune (xs.filter test) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [prune,List.foldr_cons,← prune,filter_put _ _ constant,ih,List.filter_cons]
    split <;> rfl

end RCompress.LZ.Wave.Preference

namespace RCompress.Deflate.JointFixed
open LZ LZ.Wave Joint

def perLength (r : Request) (i n : Nat) :=
  ((Test.flat fixedPrice 10).order r.width r.work.cap).prune
    ((admitted r.work.restricted r.work.cap i).filter (byLength n))

theorem lengths (r : Request) (i n : Nat) : keep r i n = perLength r i n := by
  apply Preference.filter_prune
  intro t u h
  change Test.Related coding _ _ _ _ at h
  rcases h with rfl|⟨_,ht,hu,edge⟩
  · rfl
  · cases t <;> cases u <;> try contradiction
    have len := edge.size
    simp only [byLength,Token.size] at *
    rw [len]

end RCompress.Deflate.JointFixed
