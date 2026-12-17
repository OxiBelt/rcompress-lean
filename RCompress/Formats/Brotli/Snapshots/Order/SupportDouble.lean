import RCompress.Formats.Brotli.Snapshots.Order.GroupMasks

namespace RCompress.Brotli.Snapshots.OrderDP

namespace Pages
open Wire

namespace Tail

namespace Prune

namespace Ranges

open Zeta
variable {α : Type} {c : Counter α} {n w u : Nat} {xs : List Nat} {a : Array α}

def combined (c : Counter α) (a : Array α) (w j : Nat) :=
  c.put (c.read a j ||| c.read a (j+w))

def parallel (c : Counter α) (a : Array α) (w : Nat) :=
  Array.ofFn fun j : Fin a.size => combined c a w j.val

theorem combinedEq (words : c.Exact (2^n-1)) (ok : xs ⊆ List.range n)
    (h : Holds c xs w a) (j : Nat) : combined c a w j = c.put (span xs j (2*w)) := by
  rw [combined,load words ok h,load words ok h,merge]

theorem doubled (words : c.Exact (2^n-1)) (ok : xs ⊆ List.range n)
    (h : Holds c xs w a) : Holds c xs (2*w) (parallel c a w) := by
  refine ⟨by rw [parallel,Array.size_ofFn,h.1],?_⟩
  intro j small
  rw [parallel,Array.getElem?_ofFn,dite_eq_left (by rw [h.1];exact small : j < a.size)]
  exact congrArg some (combinedEq words ok h j)

def level (c : Counter α) (xs : List Nat) : Nat → Array α
  | 0 => seed c xs
  | k+1 => parallel c (level c xs k) (2^k)

theorem levels (words : c.Exact (2^n-1)) (ok : xs ⊆ List.range n) (k : Nat) :
    Holds c xs (2^k) (level c xs k) := by
  induction k with
  | zero => exact seeded c xs
  | succ k ih =>
    rw [level,Nat.pow_succ,Nat.mul_comm]
    exact doubled words ok ih

end Ranges

end Prune

end Tail

end Pages

end RCompress.Brotli.Snapshots.OrderDP
