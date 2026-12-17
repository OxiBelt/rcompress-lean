import RCompress.Formats.Brotli.Snapshots.Order.InplaceStage

namespace RCompress.Brotli.Snapshots.OrderDP

namespace Pages
open Wire

namespace Zeta

namespace Counter
variable {α : Type} (c : Counter α)

def tabulate (n : Nat) (xs : List Nat) := c.sweep c.resident n xs n

theorem sequential : c.Propagates c.resident := by
  intro xs a n k safe prev
  refine ⟨by rw [resident,length,prev.1],?_⟩
  intro m lt
  have lo : m < a.size := by rw [prev.1];exact lt
  rw [resident]
  cases on : m.testBit k with
  | false => rw [unchanged c k a a.size m (.inr on),prev.2 _ lt,keep on]
  | true => rw [changed c k a lo lo on,next safe prev lt]

theorem simultaneous : c.Propagates c.gather := fun h p => gathered h p

variable {c} {n m : Nat} {xs : List Nat}

theorem same (safe : c.Exact xs.length) (n k : Nat) :
    c.sweep c.resident n xs k = c.sweep c.gather n xs k :=
  agrees _ _ c.sequential c.simultaneous safe n k

theorem equal (safe : c.Exact xs.length) (n : Nat) :
    c.tabulate n xs = c.gatherAll n xs := same safe n n

theorem cells (safe : c.Exact xs.length) (n : Nat) :
    (c.tabulate n xs).size = 2^n := (sweepLayer c.sequential safe n n).1

theorem covers (safe : c.Exact xs.length) (bound : ∀ x ∈ xs, x < 2^n) (low : m < 2^n) :
    c.read (c.tabulate n xs) m = xs.countP (fun v => contains v m) := by
  rw [equal safe,parallel safe bound low]

end Counter

end Zeta

end Pages

end RCompress.Brotli.Snapshots.OrderDP
