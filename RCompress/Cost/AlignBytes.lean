import RCompress.Formats.Deflate.AlignSound

namespace RCompress.Deflate.Splice.Align
open Wire LZ

def overhead (p : Nat) := ceiling (p+cost p)-ceiling p

def put (xs ys : List Piece) (a : Action) :=
  xs ++ pieces (endAt 0 xs) a ++ ys

theorem aligned {p : Nat} (yes : p%8 = 0) (ys : List Piece) :
    ceiling (endAt p ys) = ceiling p + price ys := by
  rw [endAt,phase (show p%8 = 0%8 from yes),start]
  simp only [charge,Nat.zero_add,ceiling]
  omega

theorem combined (xs ys : List Piece) :
    let p := endAt 0 xs
    price (put xs ys (cheapest p)) = price xs+price ys+overhead p := by
  intro p
  have eq (xs : List Piece) : price xs = ceiling (endAt 0 xs) := start xs
  rw [eq,put,append,append,(solution (endAt 0 xs)).2.1,aligned (solution _).2.2.1,eq xs]
  have h : ceiling p ≤ ceiling (p+cost p) := by unfold ceiling;omega
  unfold overhead p at *
  omega

theorem prices (p : Nat) :
    overhead p = [0,4,3,4,2,4,1,5][p%8]?.getD 0 ∧
    cost p = [0,39,30,37,20,35,10,41][p%8]?.getD 0 := by
  have small := Nat.mod_lt p (by decide : 0 < 8)
  have cases : p%8 = 0 ∨ p%8 = 1 ∨ p%8 = 2 ∨ p%8 = 3 ∨ p%8 = 4 ∨ p%8 = 5 ∨ p%8 = 6 ∨ p%8 = 7 :=
    by omega
  rcases cases with h|h|h|h|h|h|h|h
  all_goals
    have e := Nat.mod_mod_of_dvd p (show 2 ∣ 8 by decide)
    have r : (p+3)%8 = (p%8+3)%8 := by omega
    rw [h] at e
    simp only [overhead,cost,ticks,padding,ceiling,r,← e,h]
    simp <;> omega

end RCompress.Deflate.Splice.Align
