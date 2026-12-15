import RCompress.Prefix.StepCrossing

namespace RCompress.PrefixCode.Bid
open Dual

def Positive (xs : List Nat) := ∀ f ∈ xs, 0 < f
def vector (b p : Nat) (xs : List Nat) := xs.map (choose b p)
def need (b p : Nat) (xs : List Nat) := (xs.map fun f => slots b (choose b p f)).sum

variable {xs : List Nat} {b p q : Nat}

theorem price_sum (b p : Nat) (left right : List Nat) :
    need b p (left++right) = need b p left + need b p right := by simp [need]

theorem count (b p : Nat) (xs : List Nat) : (vector b p xs).length = xs.length := List.length_map _

theorem used_eq (b p : Nat) (xs : List Nat) : PM.area b (vector b p xs) = need b p xs := by
  simp [PM.area,vector,need,slots,Function.comp_def]

theorem downward (b : Nat) (positive : Positive xs) (le : p ≤ q) :
    need b q xs ≤ need b p xs := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons f fs ih =>
    obtain ⟨live,tail⟩ := List.forall_mem_cons.mp positive
    exact Nat.add_le_add (Dual.mono b (mono live le b)) (ih tail)

theorem sufficient (depth : 0 < b) (positive : Positive xs)
    (large : ∀ f ∈ xs, atLevel f b ≤ p) : need b p xs = xs.length := by
  have eq : xs.map (fun f => slots b (choose b p f)) = xs.map (fun _ => 1) := by
    apply List.map_congr_left
    intro f mem
    rw [top (positive f mem) depth (large f mem)];simp [slots]
  rw [need,eq,List.map_const']
  simp

theorem price_zero (b : Nat) (xs : List Nat) :
    need b 0 xs = xs.length * slots b 1 := by
  induction xs with
  | nil => simp [need]
  | cons f fs ih =>
    have fixed : choose b 0 f = 1 := by simp [choose]
    rw [need,List.map_cons,List.sum_cons,fixed,List.length_cons,Nat.succ_mul]
    rw [need] at ih;omega

end RCompress.PrefixCode.Bid
