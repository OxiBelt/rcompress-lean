import RCompress.Formats.Brotli.Snapshots.Order.MiddleConstraint
import RCompress.Formats.Brotli.Snapshots.Order.LinkTable

namespace RCompress.Brotli.Snapshots.OrderDP

namespace Pages
open Wire

namespace Tail

inductive Aim
  | sum | body | two
  deriving DecidableEq, BEq, Repr

namespace Family

def target (f : Family) (n : Nat) : Aim → Reward
  | .sum => f.extreme n 4
  | .body => f.extreme n 1
  | .two => f.middle n

def Room (f : Family) := 5*f.pages ≤ 2^24

instance (f : Family) : Decidable f.Room := by unfold Room;infer_instance

theorem capOne (n x i : Nat) : utility n x i ≤ 1 := by
  rw [sparse]
  split <;> omega

theorem capGate (n x i : Nat) : gate n x i ≤ 1 := by
  rw [gate]
  split
  · exact upper
  · exact Nat.zero_le _

theorem cap (f : Family) (n i : Nat) (goal : Aim) :
    f.target n goal i < 5*f.pages := by
  have h := compatible n f.earlier i
  have a := capOne n (key f.terminal) i
  have b := capGate n (key f.terminal) i
  have c := Nat.mul_le_mul_left f.prize b
  simp only [Nat.mul_one] at c
  unfold pages
  cases goal with
  | sum => rw [target,extreme];omega
  | body => rw [target,extreme];omega
  | two =>
    rw [target,middle]
    unfold prize at c ⊢
    omega

variable {n : Nat} {f : Family}

theorem checked (room : f.Room) (goal : Aim) :
    Bounded (f.target n goal) n (2^24-1) := by
  intro m _
  have h := cap f n m goal
  unfold Room at room
  omega

theorem fits (f : Family) : f.Room ↔ f.earlier.length ≤ 3355442 := by
  unfold Room pages
  omega

theorem verified (room : f.Room) (small : n ≤ 16) (goal : Aim) :
    packed.optimize n (f.target n goal) = solution n (f.target n goal) :=
  decodeEq small (checked room goal)

end Family

end Tail

end Pages

end RCompress.Brotli.Snapshots.OrderDP
