import RCompress.Cost.RunOptimal
namespace RCompress.Brotli.Run.Winners
open Wire

def evaluate (xs : Bits) : Option (Nat × Nat) := do
  let (c,[]) ← (lengthCode 0).run xs | none
  let (3,[]) ← c.symbol.run (c.word 3) | none
  let (16,[]) ← c.symbol.run (c.word 16) | none
  some ((c.word 3).length, (c.word 16).length + 2)
def prices := [[2,3,1,4,5,0,0,0,5],[2,0,1,0,0,0,0,0,2],[2,3,4,4,0,0,0,0,1]]

def measure (xs : List Nat) : Option (List Nat × Nat) := do
  let (p,q) ← evaluate (xs.flatMap putSmall)
  let k ← best 4 8 1 ⟨some p,some q⟩
  some ((options 4 8 1).map (price 4 8 1 p q),k)

/-- For a run of eight threes with an initial anchor of eight, all three
    possibilities are strict winners under actual auxiliary codebooks. -/
theorem attained : prices.map measure =
    [some ([8,9,15],0),some ([8,6,9],1),some ([32,11,10],2)] := by decide +kernel
end RCompress.Brotli.Run.Winners
