import RCompress.Formats.Deflate.Learned.SkylineSplit

namespace RCompress.Deflate.Learned.Skyline.Network
open LZ Wave RCompress.Deflate.Dynamic

def tree (b : Books) (w : Nat) : Nat → List (Option Nat) → Node
  | 0,ds => leaf b w (ds.headD none)
  | k+1,ds =>
    let n := 2^k
    join (tree b w k (ds.take n)) (tree b w k (ds.drop n))

variable {b : Books} {w k : Nat} {xs : List (Option Nat)}

theorem models (b : Books) (w : Nat) (fits : xs.length ≤ 2^k) :
    Models b w xs (tree b w k xs) := by
  induction k generalizing xs with
  | zero =>
    cases xs with
    | nil => exact empty ..
    | cons t ts =>
      have nil : ts = [] := by
        rw [List.length_cons] at fits
        exact List.length_eq_zero_iff.mp (by omega)
      subst ts
      exact atom ..
  | succ k ih =>
    rw [Nat.pow_succ] at fits
    have left := ih (xs := xs.take (2^k)) (by rw [List.length_take];omega)
    have right := ih (xs := xs.drop (2^k)) (by rw [List.length_drop];omega)
    have correct := parallel left right
    rw [List.take_append_drop] at correct
    exact correct

def run (b : Books) (w : Nat) (ds : List Nat) :=
  let q := Bank.build b w ds
  (tree b w 5 q.toList).emit 0 29

theorem size (b : Books) (w : Nat) (ds : List Nat) :
    (Bank.build b w ds).toList.length ≤ 2^5 := by
  rw [Array.length_toList,(Bank.result b w ds).size]
  exact Nat.le_trans (Nat.min_le_left ..) (by decide)

theorem scalar (b : Books) (w : Nat) (ds : List Nat) : run b w ds = select b w ds :=
  (models b w (size b w ds)).2 _ _ (Nat.le_refl _)

theorem correct (b : Books) (wide : 0 < w) (ds : List Nat) :
    (order b w).Frontier (fun x => x ∈ ds ∧ Live b x) (run b w ds) := by
  rw [scalar]
  exact total b wide ds

end RCompress.Deflate.Learned.Skyline.Network
