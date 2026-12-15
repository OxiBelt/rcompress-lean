import RCompress.Formats.Deflate.BoundaryFloor

namespace RCompress.Deflate.Describe.Obligation
open RCompress.Deflate.Dynamic

def manyRequired (w k : Nat) := if k < 2 ∨ (k = 2 ∧ w ≠ 0) then k+1 else 1

def required (b : Batch) := List.replicate (manyRequired b.value b.more) b.value

def list (xs : List Nat) := (batches xs).flatMap required

def strong (xs : List Nat) :=
  let first := list xs
  14 + 3 * extent (starts none xs) + relaxed xs + minimum first - first.length

def proposed (b : Books) := max (refined b) (strong (b.literals++b.distances))

end RCompress.Deflate.Describe.Obligation
