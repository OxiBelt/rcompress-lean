import RCompress.Formats.Zstd.Reverse.GroupedStudy

namespace RCompress.Zstd.Backward.Deferred.Route
open LZ Wave Wave.Joint

def Charges.add (x y : Charges) : Charges :=
  ⟨x.n+y.n,x.floor+y.floor,x.full+y.full,x.restore+y.restore⟩

def total (h : Hash) (rows : List (List Cell)) :=
  rows.foldl (fun s xs => s.add (account h xs)) (⟨0,0,0,0⟩ : Charges)

def listCost (rows : List (List Cell)) :=
  (rows.map (Joint.Row.order State Unit).cost).sum

theorem sum_bound (h : Hash) (rows : List (List Cell)) (z : Charges) :
    let s := rows.foldl (fun acc xs => Charges.add acc (account h xs)) z
    s.floor ≤ z.floor + listCost rows ∧ s.full ≤ z.full + listCost rows := by
  induction rows generalizing z with
  | nil => simp [listCost]
  | cons xs ys ih =>
    have ⟨a,b⟩ := ih (z.add (account h xs))
    have one := lower h xs
    have two := full h xs
    simp only [listCost,List.foldl_cons,List.map_cons,List.sum_cons,Charges.add] at a b ⊢
    omega

theorem entire (h : Hash) (rows : List (List Cell)) (test scan extra : Nat)
    (live : 0 < (total h rows).n) (inside : extra < (total h rows).limit test scan) :
    (total h rows).estimated test scan extra < test*listCost rows := by
  apply Nat.lt_of_lt_of_le (((total h rows).works test scan extra live).mp inside)
  apply Nat.mul_le_mul_left
  have low := (sum_bound h rows ⟨0,0,0,0⟩).1
  simpa only [total,Nat.zero_add] using low

end RCompress.Zstd.Backward.Deferred.Route
