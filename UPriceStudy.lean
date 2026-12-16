import RCompress.Formats.Zstd.Reverse.MergeSaving

open RCompress Zstd Zstd.Quotient Backward.Fuse

def main : IO Unit := do
  IO.println "tail,n,length,old_bits,new_bits,penalty,minimum,net"
  for (tail,id) in ([[],[⟨1,3,4⟩],[⟨18,17,67⟩,⟨0,1,8⟩]] : List (List Sequence)).zipIdx do
    for n in [2,3,4,5,8,12,16,24,32] do
      for x in [3,4,33,34,35] do
        let old := Sequence.mk 2 7 x :: (List.replicate (n-1) ⟨0,1,x⟩ ++ tail)
        let new := Sequence.mk 2 7 (x*n) :: tail
        let a := tally new
        let b := tally old
        let debit := gap a.state b.state
        unless credit new old ≤ b.bits do throw <| IO.userError "chain"
        IO.println s!"{id},{n},{x},{b.bits},{a.bits},{debit},{9*(n-1)},{b.bits-a.bits-debit}"
