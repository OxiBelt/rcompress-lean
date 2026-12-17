import RCompress.Formats.Brotli.Snapshots.Order.FifthDigit

namespace RCompress.Brotli.Snapshots.OrderDP

namespace Pages
open Wire

namespace Tail

namespace Prune

namespace Ranges

namespace Scored
open Zeta

def budget (n b k : Nat) := 5*(b*bits n)+k*bits n

def left (n b score : Nat) := unpackLeft (budget n b 4 - score)
def right (n b score : Nat) := unpackRight (budget n b 1 - score)

variable {n : Nat} {f : Family} {o : List Nat}

theorem sumScore (v : f.Valid n) (k : Nat) (perm : o.Perm (List.range n)) :
    budget n f.earlier.length k - objective (f.extreme n k) o =
      5*(f.point o).prior + k*(f.point o).last := by
  have eq := Family.budget v perm k
  rw [budget,←eq,Nat.add_sub_cancel_left]

theorem first (v : f.Valid n) (small : n ≤ 16) (perm : o.Perm (List.range n)) :
    left n f.earlier.length (objective (f.target n .sum) o) = f.point o := by
  rw [left,Family.target,sumScore v 4 perm]
  exact recoverLeft _ (Family.bounded v perm small).1

theorem second (v : f.Valid n) (small : n ≤ 16) (perm : o.Perm (List.range n)) :
    right n f.earlier.length (objective (f.target n .body) o) = f.point o := by
  rw [right,Family.target,sumScore v 1 perm,Nat.one_mul]
  exact recoverRight _ (Family.bounded v perm small).1

theorem capacity (n b : Nat) (small : n ≤ 16) (size : b < 4096) :
    budget n b 4 + 4 < 2^17 ∧ budget n b 1 < 2^17 ∧
    b*bits n + (4*b+1) < 2^15 := by
  have h := (Family.four n).mpr small
  have p := Nat.mul_le_mul (by omega : b ≤ 4095) h
  unfold budget
  omega

end Scored

end Ranges

end Prune

end Tail

end Pages

end RCompress.Brotli.Snapshots.OrderDP
