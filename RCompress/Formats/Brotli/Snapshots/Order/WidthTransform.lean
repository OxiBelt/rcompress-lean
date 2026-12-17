import RCompress.Formats.Brotli.Snapshots.Order.RequiredMasks

namespace RCompress.Brotli.Snapshots.OrderDP

namespace Pages
open Wire

namespace Zeta

namespace Counter
variable {α : Type} (c : Counter α)

def read (a : Array α) (m : Nat) : Nat := (a[m]?.map c.get).getD 0

def combine (a : Array α) (k m : Nat) :=
  c.read a m + if m.testBit k then c.read a (drop m k) else 0

/-- Parallel reference. All output cells read from the previous complete layer. -/
def gather (a : Array α) (k : Nat) : Array α :=
  Array.ofFn fun i : Fin a.size => c.put (c.combine a k i.val)

variable {c} {n m k : Nat} {a : Array α} {xs : List Nat}

theorem readLayer (safe : c.Exact xs.length) (prev : c.Layer xs n k a) (lt : m < 2^n) :
    c.read a m = count xs k m := by
  rw [read,prev.2 m lt,Option.map_some,Option.getD_some]
  exact safe _ List.countP_le_length

theorem smaller (on : m.testBit k) : drop m k < m :=
  (earlier (n := k+1) (present.mpr ⟨Nat.lt_succ_self _,on⟩)).1

theorem next (safe : c.Exact xs.length) (prev : c.Layer xs n k a) (lt : m < 2^n) :
    c.combine a k m = count xs (k+1) m := by
  rw [combine,readLayer safe prev lt,step]
  split
  next on => rw [readLayer safe prev (Nat.lt_trans (smaller on) lt)]
  next => rw [Nat.add_zero]

theorem gathered (safe : c.Exact xs.length) (prev : c.Layer xs n k a) :
    c.Layer xs n (k+1) (c.gather a k) := by
  refine ⟨by rw [gather,Array.size_ofFn,prev.1],?_⟩
  intro m lt
  rw [gather,Array.getElem?_ofFn,dite_eq_left (show m < a.size by rw [prev.1];exact lt)]
  exact congrArg (fun x => some (c.put x)) (next safe prev lt)

end Counter

end Zeta

end Pages

end RCompress.Brotli.Snapshots.OrderDP
