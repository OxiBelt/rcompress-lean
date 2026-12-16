import RCompress.Formats.Deflate.Learned.SkylineAlgebra

namespace RCompress.Deflate.Learned.Skyline
open RCompress.Deflate.Dynamic

def walk (b : Books) (w : Nat) : List Nat → Nat → Nat → Nat × List Nat
  | [],_,hi => (hi,[])
  | d::ds,lo,hi =>
    let x := cell b w d
    let rest := walk b w ds (max lo x.lane) hi
    (min x.cost rest.1,
      if lo < x.lane ∧ x.cost < rest.1 then d::rest.2 else rest.2)

def scan (b : Books) (w : Nat) (ds : List Nat) (lo hi : Nat) := (walk b w ds lo hi).2

variable {b : Books} {w d lo hi : Nat} {ds : List Nat}

theorem minimum (b : Books) (w : Nat) (ds : List Nat) (lo : Nat) (small : hi ≤ 29) :
    (walk b w ds lo hi).1 = min (summary b w ds).cost hi := by
  induction ds generalizing lo with
  | nil => exact (Nat.min_eq_right small).symm
  | cons x xs ih =>
    simp only [walk,summary,combine,ih,Nat.min_assoc]

theorem step (b : Books) (w d : Nat) (ds : List Nat) (lo : Nat) (small : hi ≤ 29) :
    scan b w (d::ds) lo hi =
      let v := scan b w ds (max lo (min w d)) hi
      if lo < min w d ∧ fee b d < min (summary b w ds).cost hi then d::v else v := by
  simp only [scan,walk,cell,minimum b w _ _ small]

theorem subset (b : Books) (w : Nat) (ds : List Nat) (lo hi : Nat) :
    (scan b w ds lo hi).Sublist ds := by
  induction ds generalizing lo with
  | nil => exact .slnil
  | cons d ds ih =>
    simp only [scan,walk]
    split
    · exact List.Sublist.cons_cons _ (ih _)
    · exact List.Sublist.cons _ (ih _)

theorem split_at (b : Books) (w : Nat) (x y : List Nat) (lo : Nat) (small : hi ≤ 29) :
    scan b w (x++y) lo hi =
      scan b w x lo (min (summary b w y).cost hi) ++
      scan b w y (max lo (summary b w x).lane) hi := by
  induction x generalizing lo with
  | nil => simp [scan,walk,summary,neutral]
  | cons d ds ih =>
    have limit := Nat.le_trans (Nat.min_le_right (summary b w y).cost hi) small
    simp only [List.cons_append,step b w _ _ _ small,step b w _ _ _ limit,
      joined,combine,summary,cell,Nat.min_assoc]
    rw [ih]
    simp only [Nat.max_assoc]
    split <;> rfl

end RCompress.Deflate.Learned.Skyline
