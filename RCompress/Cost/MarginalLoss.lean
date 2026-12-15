import RCompress.Algorithms.BidMix

namespace RCompress.PrefixCode.Bid
open Dual

def first (b : Nat) (xs : List Nat) : Assignment :=
  let p := price b xs
  if p = 0 then ⟨vector b 0 xs,0⟩
  else mix b (p-1) xs (2^b-need b p xs)

variable {b p : Nat} {xs : List Nat}

structure Bounded (b : Nat) (xs : List Nat) (p : Nat) (v : Assignment) : Prop where
  chosen : Witness b p xs v.depths
  mass : PM.area b v.depths + v.gap = 2^b
  regret : p*v.gap < 2^b*peak xs

theorem start (src : Source b xs) (hit : price b xs = 0) : need b 0 xs = 2^b := by
  have lower : 2 * slots b 1 ≤ xs.length * slots b 1 :=
    Nat.mul_le_mul_right _ src.size
  have cap := fits src
  rw [hit] at cap
  have total : slots b 0 = 2^b := by simp [slots]
  have step := twice src.depth
  change slots b 0 = slots b 1 * 2 at step
  rw [price_zero] at cap ⊢
  omega

theorem above (src : Source b xs) (hit : price b xs = p+1) :
    Bounded b xs (p+1) (mix b p xs (2^b-need b (p+1) xs)) := by
  have fit := fits src
  rw [hit] at fit
  have prev := too_much src (p := p) (by omega)
  have result := chosen src.depth src.weights p (2^b-need b (p+1) xs)
  obtain ⟨f,mem,loss⟩ := result.skipped (by omega)
  have sharp := value src.depth (src.weights f mem) (Nat.lt_of_le_of_lt (Nat.zero_le _) loss)
  have enough := Nat.mul_le_mul_left (2^b) ((highest src).2.2 f mem)
  have strict := Nat.mul_lt_mul_of_pos_left loss (Nat.succ_pos p)
  rw [sharp] at strict
  exact ⟨result.stable,result.charged.trans (Nat.add_sub_of_le fit),
    Nat.lt_of_lt_of_le strict enough⟩

theorem bound (src : Source b xs) : Bounded b xs (price b xs) (first b xs) := by
  rw [first]
  cases hit : price b xs with
  | zero =>
    refine ⟨aligned src.depth src.weights 0,?_,?_⟩
    · exact (used_eq b 0 xs).trans (start src hit)
    · exact Nat.mul_pos (Nat.two_pow_pos _) (highest src).1
  | succ p => exact above src hit

end RCompress.PrefixCode.Bid
