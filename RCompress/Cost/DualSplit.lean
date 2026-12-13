import RCompress.Cost.DualCost

namespace RCompress.Brotli.Run.Dual
open Aux.Factor

def positives : List Nat := [1,2,3,4,5,6,16,7,8,9,10,11,12,13,14,15]

def nonzero (p : Nat) (bs : List Piece) :=
  least (fun a => sum p (rate bs a 0) positives)

def zeros (p : Nat) (bs : List Piece) :=
  least (fun b => sum p (rate bs 0 b) [0,17])

def estimate (p : Nat) (bs : List Piece) := nonzero p bs + zeros p bs

variable {a b : Nat} {bs : List Piece}

theorem zeros_eq (good : Good bs) (a b : Nat) :
    ∀ w ∈ [0,17], rate bs a b w = rate bs 0 b w := by
  intro w inside
  simp at inside
  rcases inside with rfl|rfl
  · funext d
    have x : (Grid.mk a b).model 0 d 0 = (Grid.mk 0 b).model 0 d 0 := rfl
    have y : (Grid.mk a b).model 0 d (tag 0) = (Grid.mk 0 b).model 0 d (tag 0) := rfl
    simp only [rate,tariff,samePrice x y]
    rfl
  · funext d
    have empty : group bs 17 = [] := by
      apply List.filter_eq_nil_iff.mpr
      intro item hit
      have := good item hit
      simp;omega
    simp [rate,tariff,Grid.lock,empty,total]

theorem same_cost (p : Nat) (R S : Deflate.Describe.Joint.Tariff) (ws : List Nat)
    (eq : ∀ w ∈ ws, R w = S w) : sum p R ws = sum p S ws := by
  rw [sum,sum]
  apply congrArg List.sum
  apply List.map_congr_left
  intro i m
  simp only [lower,eq i m]

theorem regroup (p : Nat) (R : Deflate.Describe.Joint.Tariff) :
    sum p R clOrder = sum p R positives + sum p R [0,17] := by
  simp only [sum,clOrder,positives,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  omega

theorem split (p : Nat) (good : Good bs) (ga : a < 6) (gb : b < 6) :
    estimate p bs ≤ sum p (rate bs a b) clOrder := by
  have both : ∀ w ∈ positives, rate bs a b w = rate bs a 0 w := by
    have free : ∀ w ∈ positives, w ≠ 0 ∧ w ≠ 17 := by decide +kernel
    exact fun _ h => isolate bs a b (free _ h).1 (free _ h).2
  rw [regroup,same_cost p _ _ _ both,same_cost p _ _ _ (zeros_eq good a b)]
  exact Nat.add_le_add (minimum _ ga) (minimum _ gb)

end RCompress.Brotli.Run.Dual
