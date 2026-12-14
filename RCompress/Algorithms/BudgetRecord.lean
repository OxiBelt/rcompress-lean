import RCompress.Cost.BudgetCompact

namespace RCompress.Brotli.Retention
open Resize

theorem Words.compress (x y : Words) (d : Nat) :
    ((x.compact d).join y).compact d = (x.join y).compact d := by
  cases x <;> cases y <;> simp [join,compact] <;> grind [compact,join]

theorem merge (p q : Budget) (d : Nat) :
    ((p.compact d).join q).compact d = (p.join q).compact d := by
  simp only [Budget.join,Budget.compact,Words.compress]

theorem canonical (ss : List Site) (a d : Nat) :
    summary a d ss = (collect a d ss).compact d := by
  induction ss with
  | nil => rfl
  | cons x xs ih => rw [summary,collect,ih,merge,comm,merge,comm]

def update (a d : Nat) (p : Budget) (s : Site) :=
  (p.join (observe a d s)).compact d

/-- A left fold, compact after each event. -/
def accumulate (a d : Nat) (xs : List Site) :=
  xs.foldl (update a d) {}

theorem accumulate_eq (a d : Nat) (xs : List Site) :
    accumulate a d xs = summary a d xs := by
  have loop (ys : List Site) (p : Budget) :
      ys.foldl (update a d) (p.compact d) = (p.join (collect a d ys)).compact d := by
    induction ys generalizing p with
    | nil => rw [List.foldl_nil,collect,stop]
    | cons y ys ih => rw [List.foldl_cons,update,merge,ih,assoc,collect]
  rw [accumulate,canonical]
  have h := loop xs {}
  rwa [start] at h

end RCompress.Brotli.Retention
