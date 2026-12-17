import RCompress.Formats.Brotli.Snapshots.Order.TwinLookup

namespace RCompress.Brotli.Snapshots.OrderDP

namespace Pages
open Wire

namespace Tail

namespace Prune

namespace Ranges

open Zeta

variable {α : Type}

def Holds (c : Counter α) (xs : List Nat) (w : Nat) (a : Array α) :=
  a.size = groups xs ∧
  ∀ j, j < groups xs → a[j]? = some (c.put (span xs j w))

def seed (c : Counter α) (xs : List Nat) : Array α :=
  let a := xs.toArray
  Array.ofFn fun j : Fin (groups xs) => c.put (key (Page.chunk a 8 j.val))

theorem seeded (c : Counter α) (xs : List Nat) : Holds c xs 1 (seed c xs) := by
  refine ⟨by simp [seed],?_⟩
  intro j lt
  simp [seed,lt,initial]

variable {c : Counter α} {n w : Nat} {xs : List Nat} {a : Array α}

theorem load (words : c.Exact (2^n-1)) (ok : xs ⊆ List.range n)
    (h : Holds c xs w a) (j : Nat) : c.read a j = span xs j w := by
  rw [Counter.read]
  by_cases low : j < groups xs
  · have small := limit ok j w
    rw [h.2 _ low,Option.map_some,Option.getD_some,words _ (by omega)]
  · rw [Array.getElem?_eq_none (by rw [h.1];omega),past (Nat.le_of_not_gt low)]
    rfl

theorem size (xs : List Nat) : (groups xs ≤ 4096 ↔ xs.length ≤ 32768) :=
  Page.minimal (by decide : 0 < 8)

end Ranges

end Prune

end Tail

end Pages

end RCompress.Brotli.Snapshots.OrderDP
