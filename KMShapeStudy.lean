import RCompress.Formats.Zstd.Huffman.Alternating.CountSupport

import Std.Data.HashSet
open RCompress Zstd.FSE Zstd.Huffman.Alternating

def main : IO Unit := do
  IO.println "mass,slots,tables,distinct,multiple,with_negative,with_hole"
  for m in [0,1,2,3,4,8,16,32,64] do
    for k in [:4] do
      let ps := tables m k
      let distinct := (Std.HashSet.ofList ps).size
      let live := ps.countP (fun w => decide (multiple w))
      let signed := ps.countP (·.contains (-1))
      let holes := ps.countP (·.contains 0)
      unless distinct == ps.length && ps.all (fun w => fit m w && w.length ≤ k) do
        throw <| IO.userError "table"
      IO.println s!"{m},{k},{ps.length},{distinct},{live},{signed},{holes}"
