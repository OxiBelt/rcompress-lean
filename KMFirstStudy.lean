import RCompress.Formats.Zstd.Huffman.Alternating.LowestStates

open RCompress Zstd Zstd.FSE Zstd.Huffman

def main : IO Unit := do
  IO.println "log,mass0,symbol,states,first,terminal_width,zero_width"
  for d in [5,6] do
    for n in [1:2^d] do
      let t := build d [Int.ofNat n,Int.ofNat (2^d-n)]
      for s in [0,1] do
        let states := t.source s
        let some (i,j,bits) := encodeDual t [s,s] | throw <| IO.userError "two"
        let rank := states.countP (fun u => t.cells[u]!.interval.width == 0)
        let w := t.cells[i]!.interval.width
        unless w > 0 && i == j && states.all (i ≤ ·) && bits.isEmpty do
          throw <| IO.userError "state"
        IO.println s!"{d},{n},{s},{states.length},{i},{w},{rank}"
