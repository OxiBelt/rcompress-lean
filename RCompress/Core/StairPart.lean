import RCompress.Core.StairMultiply
import Std

namespace RCompress.Stair

/-- Number of rows with leading coordinate strictly smaller than n,
    when d additional coordinates follow it. -/
def below (n d : Nat) := if n = 0 then 0 else small (n-1) (d+1)

@[simp] theorem zeroBelow (d : Nat) : below 0 d = 0 := rfl

theorem topBelow (d n : Nat) : below (n+1) d = volume n (d+1) := by
  simp [below,small_eq]

theorem interval (n d : Nat) : below (n+1) d = below n d + volume n d := by
  rw [topBelow]
  cases n with
  | zero => simp [one]
  | succ n => rw [topBelow,step,Nat.add_comm]

theorem mono {i j : Nat} (d : Nat) (le : i ≤ j) : below i d ≤ below j d := by
  induction j with
  | zero => rw [show i = 0 by omega];exact Nat.le_refl _
  | succ j ih =>
    by_cases same : i = j+1
    · rw [same];exact Nat.le_refl _
    rw [interval]
    have := ih (by omega)
    omega

def Ordered (n : Nat) : List Nat → Prop
  | [] => True
  | x::xs => x ≤ n ∧ Ordered x xs

def rank : List Nat → Nat
  | [] => 0
  | x::xs => below x xs.length + rank xs

theorem range {xs : List Nat} {n : Nat} (ok : Ordered n xs) : rank xs < volume n xs.length := by
  induction xs generalizing n with
  | nil => exact positive _ _
  | cons x xs ih =>
    obtain ⟨le,tail⟩ := ok
    have low := ih tail
    have high := mono xs.length (Nat.succ_le_succ le)
    rw [interval x,topBelow] at high
    rw [rank,List.length_cons];omega

theorem strict {n m : Nat} (d : Nat) (lt : n < m) : volume n (d+1) < volume m (d+1) := by
  have hi := mono (i := n+1) d lt
  rw [← topBelow,← topBelow,interval m]
  have p := positive m d
  omega

end RCompress.Stair
